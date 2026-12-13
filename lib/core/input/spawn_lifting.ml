(** Spawned closures as tasks. A lambda passed to [Domain.spawn] that is not a call of a
    task with captured values becomes a top-level function of the variables it captures,
    whose contract is the spawn's choices [given pre], [given post r] and [given abort e],
    and which a synthesized [Ghost.Task] facade names. A spawned call of a top-level
    function without a facade gets one, whose contract is the function's own. *)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )
let error loc message = Error (Report.error Type loc message)

(** The prefix of the names of lifted spawned lambdas. *)
let prefix = "caravan_spawn_"

(** Whether [procedure], a Raven procedure's name, is a lifted spawned lambda. *)
let is_lifted procedure = String.is_substring procedure ~substring:prefix

(** The prefix of the facades made for spawned functions without one. *)
let task_prefix = "Caravan_task_"

let is_made_task name = String.is_prefix name ~prefix:task_prefix

type enclosing = { module_name : string; parameters : S.proof_module_parameter list }
(** A source module enclosing a spawn: its name, and its parameters as a proof module's.
*)

type spawn = {
  call : Typedtree.expression;  (** The application of [Domain.spawn]. *)
  thunk : Typedtree.expression;
  item : Location.t;  (** The enclosing item of its structure. *)
  modules : enclosing list;  (** The modules around that structure, outermost first. *)
  binders : (Ident.t * Types.type_expr) list;  (** The variables the item binds. *)
}

(** The variables that [visit] binds in patterns, with their types. *)
let binders visit =
  let found = ref [] in
  let pat (type k) iterator (p : k Typedtree.general_pattern) =
    begin match p.pat_desc with
    | Tpat_var (id, _, _) -> found := (id, p.pat_type) :: !found
    | Tpat_alias (_, id, _, _, _) -> found := (id, p.pat_type) :: !found
    | _ -> ()
    end;
    Tast_iterator.default_iterator.pat iterator p
  in
  let iterator = { Tast_iterator.default_iterator with pat } in
  visit iterator;
  List.rev !found

let rec qualid_of_longident (l : Longident.t) =
  match l with
  | Lident x -> Some (S.Qid (S.mk_id ~loc:Location.none x))
  | Ldot (l, x) ->
      Option.map (qualid_of_longident l.txt) ~f:(fun q ->
          S.Qdot (q, S.mk_id ~loc:x.loc x.txt))
  | Lapply _ -> None

(** The parameter of a source functor, as a proof module's. *)
let parameter (p : Typedtree.functor_parameter) =
  match p with
  | Unit -> Some (S.Proof_unit_parameter Location.none)
  | Named (Some id, _, { mty_desc = Tmty_ident (_, lid); _ }) ->
      Option.map (qualid_of_longident lid.txt) ~f:(fun q ->
          S.Proof_named_parameter (S.mk_id ~loc:lid.loc (Ident.name id), q))
  | Named _ -> None

let rec spawns modules (items : Typedtree.structure_item list) =
  List.concat_map items ~f:(fun item ->
      match item.str_desc with
      | Tstr_value _ ->
          let bound = binders (fun iterator -> iterator.structure_item iterator item) in
          let found = ref [] in
          let expr iterator (e : Typedtree.expression) =
            begin match e.exp_desc with
            | Texp_apply ({ exp_desc = Texp_ident (path, _, _); _ }, [ (_, Arg thunk) ])
              when Poly.equal (Domain_primitives.operation path) (Some Spawn) ->
                found :=
                  { call = e; thunk; item = item.str_loc; modules; binders = bound }
                  :: !found
            | _ -> ()
            end;
            Tast_iterator.default_iterator.expr iterator e
          in
          let iterator = { Tast_iterator.default_iterator with expr } in
          iterator.structure_item iterator item;
          List.rev !found
      | Tstr_module { mb_id = Some id; mb_expr; _ } ->
          let rec body parameters (m : Typedtree.module_expr) =
            match m.mod_desc with
            | Tmod_structure s ->
                spawns
                  (modules
                  @ [ { module_name = Ident.name id; parameters = List.rev parameters } ]
                  )
                  s.str_items
            | Tmod_functor (p, m) -> (
                match parameter p with Some p -> body (p :: parameters) m | None -> [])
            | Tmod_constraint (m, _, _, _) -> body parameters m
            | _ -> []
          in
          body [] mb_expr
      | _ -> [])

(** The function a spawned call of a known function with captured values calls. *)
let called_function (thunk : Typedtree.expression) =
  let simple (e : Typedtree.expression) =
    match e.exp_desc with
    | Texp_ident _ | Texp_constant _ | Texp_construct (_, _, []) -> true
    | _ -> false
  in
  match thunk.exp_desc with
  | Texp_ident (_, name, _) -> Some name.txt
  | Texp_function ([ _ ], Tfunction_body body) ->
      begin match body.exp_desc with
      | Texp_apply ({ exp_desc = Texp_ident (_, name, _); _ }, arguments)
        when List.for_all arguments ~f:(function _, Arg e -> simple e | _ -> false) ->
          Some name.txt
      | _ -> None
      end
  | _ -> None

let rec qualid_text = function
  | S.Qid id -> id.pid_str
  | Qdot (q, id) -> qualid_text q ^ "." ^ id.pid_str

let final = function S.Qid id | Qdot (_, id) -> id.pid_str

(** Whether a facade may name [operation]: one names a function of the same name, which
    module aliases and functor applications can make the same function. *)
let rec has_task operation (declarations : S.proof_decl list) =
  List.exists declarations ~f:(function
    | S.Proof_task { task_operation; _ } ->
        String.equal (final task_operation) (final operation)
    | Proof_module { module_declarations; _ } -> has_task operation module_declarations
    | _ -> false)

(** Where a spawn's choices are written: a step of a proof outline, or a comment after the
    call. *)
type place = Outline of Location.t | Inline of Location.t

(** Where the code that an annotation written at [start] follows ends: before the
    whitespace and comments in between. *)
let rec anchor ~text ~comments i =
  if i > 0 && Char.is_whitespace text.[i - 1] then anchor ~text ~comments (i - 1)
  else
    match
      List.find comments ~f:(fun (_, (at : Location.t)) -> at.loc_end.pos_cnum = i)
    with
    | Some (_, (at : Location.t)) -> anchor ~text ~comments at.loc_start.pos_cnum
    | None -> i

(** The choices made at [call], in a proof outline or after the call, with the place that
    makes them. *)
let choices ~text ~comments annotations (call : Typedtree.expression) =
  let at_call (a : Annotation.t) =
    Poly.equal (Annotation.kind a) Annotation.Choices
    &&
    match a.outline with
    | Some outline ->
        Option.exists outline.target ~f:(fun target ->
            Declaration_scope.same_place target call.exp_loc)
    | None ->
        anchor ~text ~comments a.loc.loc_start.pos_cnum = call.exp_loc.loc_end.pos_cnum
  in
  match List.filter annotations ~f:at_call with
  | [] -> Ok None
  | [ a ] ->
      let* choices = Annotation.callback_choices a in
      let place =
        match a.origin with Some origin -> Outline origin.loc | None -> Inline a.loc
      in
      Ok (Some (choices, place))
  | _ :: a :: _ -> error a.loc "A call has at most one set of choices"

(** The parameters of a lifted spawn: the variables of the enclosing item that the body
    uses, then those that only the choices name. *)
let parameters spawn (body : Typedtree.expression) (chosen : S.callback_choices option) =
  let local = binders (fun iterator -> iterator.expr iterator body) in
  let used = ref [] in
  let expr iterator (e : Typedtree.expression) =
    begin match e.exp_desc with
    | Texp_ident (Pident id, _, _)
      when List.exists spawn.binders ~f:(fun (b, _) -> Ident.same b id)
           && not (List.exists local ~f:(fun (b, _) -> Ident.same b id)) ->
        if not (List.exists !used ~f:(fun (b, _) -> Ident.same b id)) then
          used := (id, e.exp_type) :: !used
    | _ -> ()
    end;
    Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with expr } in
  iterator.expr iterator body;
  let captured = List.rev !used in
  let named =
    Option.value_map chosen ~default:[] ~f:(fun (c : S.callback_choices) ->
        List.concat_map c.choices ~f:(fun choice ->
            let bound = List.concat_map choice.choice_params ~f:S.pat_names in
            List.filter (S.term_names choice.choice_body) ~f:(fun x ->
                not (List.mem bound x ~equal:String.equal))))
  in
  let extra =
    List.filter_map (List.dedup_and_sort named ~compare:String.compare) ~f:(fun x ->
        if List.exists captured ~f:(fun (id, _) -> String.equal (Ident.name id) x) then
          None
        else List.find spawn.binders ~f:(fun (id, _) -> String.equal (Ident.name id) x))
  in
  captured @ extra

type lifted = {
  name : string;
  modules : enclosing list;
  arguments : string list;
  typed_arguments : string list;  (** The parameters with their OCaml types. *)
  thunk_loc : Location.t;
  item_loc : Location.t;
  header : string;  (** The contract's header, [r = spawn_1 x y]. *)
  clauses : S.contract -> S.contract;  (** Its clauses, the spawn's choices. *)
  call_loc : Location.t;
  consumed : place option;
}

let lift ~index spawn (chosen : (S.callback_choices * place) option) =
  let loc = spawn.call.exp_loc in
  let* body =
    match spawn.thunk.exp_desc with
    | Texp_function ([ _ ], Tfunction_body body) -> Ok body
    | _ ->
        error spawn.thunk.exp_loc "A spawned closure other than a lambda (fun () -> ...)"
  in
  let name = Printf.sprintf "%s%d" prefix index in
  let parameters = parameters spawn body (Option.map chosen ~f:fst) in
  let typed_arguments =
    List.map parameters ~f:(fun (id, t) ->
        Stdlib.Format.asprintf "(%s : %a)" (Ident.name id) Printtyp.type_expr t)
  in
  let* () =
    match
      List.find parameters ~f:(fun (_, t) ->
          match Types.get_desc (Ctype.expand_head spawn.call.exp_env t) with
          | Tarrow _ -> true
          | _ -> false)
    with
    | Some (id, _) ->
        error loc
          (Printf.sprintf "A spawned closure capturing the function %s" (Ident.name id))
    | None -> Ok ()
  in
  let choice given =
    Option.bind chosen ~f:(fun (c, _) ->
        List.find c.S.choices ~f:(fun choice ->
            String.equal choice.choice_name.pid_str given))
  in
  let* () =
    match chosen with
    | None -> Ok ()
    | Some (c, _) -> (
        match
          List.find c.choices ~f:(fun choice ->
              not
                (List.mem [ "pre"; "post"; "abort" ] choice.choice_name.pid_str
                   ~equal:String.equal))
        with
        | Some other ->
            error other.choice_loc
              (Printf.sprintf
                 "Domain.spawn's given predicates are pre, post r and abort e, not %s"
                 other.choice_name.pid_str)
        | None ->
            if Option.is_some c.choices_carried || not (List.is_empty c.choices_implicit)
            then error loc "Domain.spawn's choices take no carried or implicit values"
            else Ok ())
  in
  let named given default =
    match Option.map (choice given) ~f:(fun c -> c.S.choice_params) with
    | Some [ { pat_desc = Pid x; _ } ] -> Ok x.pid_str
    | None | Some [ { pat_desc = Pwild; _ } ] -> Ok default
    | Some (p :: _) -> error p.pat_loc "A name or _ for the given predicate's parameter"
    | Some [] -> error loc "The given predicate's parameter"
  in
  let* result = named "post" "spawned" in
  let* raised = named "abort" "raised" in
  let arguments = List.map parameters ~f:(fun (id, _) -> Ident.name id) in
  let header =
    String.concat
      [
        result;
        " = ";
        name;
        (if List.is_empty arguments then " ()"
         else String.concat (List.map arguments ~f:(fun x -> " " ^ x)));
      ]
  in
  let body given = Option.map (choice given) ~f:(fun c -> c.S.choice_body) in
  let clauses (contract : S.contract) =
    {
      contract with
      requires = Option.to_list (body "pre");
      ensures = Option.to_list (body "post");
      raises =
        Option.value_map (body "abort") ~default:[] ~f:(fun t ->
            [ ({ S.pat_desc = Pid (S.mk_id ~loc raised); pat_loc = loc }, Some t) ]);
    }
  in
  Ok
    {
      name;
      modules = spawn.modules;
      arguments;
      typed_arguments;
      thunk_loc = spawn.thunk.exp_loc;
      item_loc = spawn.item;
      header;
      clauses;
      call_loc = loc;
      consumed = Option.map chosen ~f:snd;
    }

(** [loc] moved to the zero-width place just before [s]'s offset [delta] back. *)
let before (s : Lexing.position) delta =
  { s with pos_cnum = Int.max 0 (s.pos_cnum - delta) }

let relocate loc =
  let mapper = { Ast_mapper.default_mapper with location = (fun _ _ -> loc) } in
  mapper

let parse_expression text loc =
  let e = Parse.expression (Lexing.from_string text) in
  (relocate loc).expr (relocate loc) e

(** [structure] with each lifted spawn's lambda replaced by a call of its function,
    defined just before the enclosing item. *)
let rewrite (structure : Parsetree.structure) (lifted : lifted list) =
  let call (l : lifted) =
    let arguments = if List.is_empty l.arguments then [ "()" ] else l.arguments in
    parse_expression
      (Printf.sprintf "fun () -> %s %s" l.name (String.concat ~sep:" " arguments))
      l.thunk_loc
  in
  let bodies = ref [] in
  let expr mapper (e : Parsetree.expression) =
    match
      List.find lifted ~f:(fun l -> Declaration_scope.same_place l.thunk_loc e.pexp_loc)
    with
    | Some l ->
        begin match e.pexp_desc with
        | Pexp_function (_, _, Pfunction_body body) ->
            bodies := (l.name, mapper.Ast_mapper.expr mapper body) :: !bodies;
            call l
        | _ -> Ast_mapper.default_mapper.expr mapper e
        end
    | None -> Ast_mapper.default_mapper.expr mapper e
  in
  let mapper = { Ast_mapper.default_mapper with expr } in
  let definition (l : lifted) =
    let start = l.item_loc.loc_start in
    let loc =
      { Location.loc_start = before start 1; loc_end = start; loc_ghost = true }
    in
    let parameters =
      if List.is_empty l.typed_arguments then [ "()" ] else l.typed_arguments
    in
    let item =
      match
        Parse.implementation
          (Lexing.from_string
             (Printf.sprintf "let %s %s = __spawned_body" l.name
                (String.concat ~sep:" " parameters)))
      with
      | [ item ] -> begin
          let item = (relocate l.thunk_loc).structure_item (relocate l.thunk_loc) item in
          match item.pstr_desc with
          | Pstr_value (flag, [ binding ]) ->
              { Parsetree.pstr_desc = Pstr_value (flag, [ binding ]); pstr_loc = loc }
          | _ -> item
        end
      | _ -> assert false
    in
    let body = List.Assoc.find_exn !bodies l.name ~equal:String.equal in
    let substitute =
      {
        Ast_mapper.default_mapper with
        expr =
          (fun m (e : Parsetree.expression) ->
            match e.pexp_desc with
            | Pexp_ident { txt = Lident "__spawned_body"; _ } -> body
            | _ -> Ast_mapper.default_mapper.expr m e);
      }
    in
    substitute.structure_item substitute item
  in
  (* Each lifted function goes just before its item, in that item's structure. *)
  let structure_with_definitions mapper items =
    List.concat_map items ~f:(fun (item : Parsetree.structure_item) ->
        let item = mapper.Ast_mapper.structure_item mapper item in
        let here =
          List.filter lifted ~f:(fun l ->
              Declaration_scope.same_place l.item_loc item.pstr_loc)
        in
        List.map here ~f:definition @ [ item ])
  in
  let mapper = { mapper with structure = structure_with_definitions } in
  mapper.structure mapper structure

(** [outline] without the steps at the places [consumed]. *)
let rec without_steps consumed (outline : S.outline) =
  {
    outline with
    outline_steps =
      List.filter_map outline.outline_steps ~f:(function
        | S.At { action = Choices; action_loc; _ }
          when List.exists consumed ~f:(Declaration_scope.same_place action_loc) ->
            None
        | Nested o -> Some (S.Nested (without_steps consumed o))
        | step -> Some step);
  }

(** [proof] with [f] applied to its outlines, those of its modules included. *)
let map_outlines f (proof : S.proof_file) =
  let rec declarations ds =
    List.map ds ~f:(function
      | S.Proof_module m ->
          S.Proof_module
            {
              m with
              module_outlines = List.map m.module_outlines ~f;
              module_declarations = declarations m.module_declarations;
            }
      | Proof_definition d ->
          Proof_definition
            {
              d with
              module_outlines = List.map d.module_outlines ~f;
              module_declarations = declarations d.module_declarations;
            }
      | d -> d)
  in
  {
    proof with
    S.outlines = List.map proof.outlines ~f;
    declarations = declarations proof.declarations;
  }

(** [proof] without the steps that [inside] selects, by the places of their text, and
    those steps; a step at the lambda's return becomes its function's. *)
let moved_steps inside proof =
  let moved = ref [] in
  let selected = function
    | S.At { action_loc; _ } -> inside action_loc
    | Let _ | On_return _ | Initially _ | Nested _ -> false
  in
  let take (o : S.outline) =
    let steps, kept = List.partition_tf o.outline_steps ~f:selected in
    moved := !moved @ steps;
    { o with outline_steps = kept }
  in
  let proof = map_outlines take proof in
  let steps =
    List.map !moved ~f:(function
      | S.At { action = Return; action_loc; _ } ->
          S.On_return { return_loc = action_loc; return_adapter = false }
      | step -> step)
  in
  (steps, proof)

(** [declarations] with [added] and [outlines] in the proof module of the source modules
    [modules], which is created if missing. *)
let rec add_at modules ~added ~outlines (proof : S.proof_file) =
  match modules with
  | [] ->
      {
        proof with
        S.declarations = proof.declarations @ added;
        outlines = proof.outlines @ outlines;
      }
  | m :: rest ->
      let inner (declarations, module_outlines) =
        let p =
          add_at rest ~added ~outlines
            { S.declarations; outlines = module_outlines; closures = [] }
        in
        (p.declarations, p.outlines)
      in
      let found = ref false in
      let declarations =
        List.map proof.declarations ~f:(function
          | S.Proof_module p when String.equal p.module_name.pid_str m.module_name ->
              found := true;
              let module_declarations, module_outlines =
                inner (p.module_declarations, p.module_outlines)
              in
              S.Proof_module { p with module_declarations; module_outlines }
          | d -> d)
      in
      let declarations =
        if !found then declarations
        else
          let module_declarations, module_outlines = inner ([], []) in
          declarations
          @ [
              S.Proof_module
                {
                  module_name = S.mk_id ~loc:Location.none m.module_name;
                  module_parameters = m.parameters;
                  module_declarations;
                  module_outlines;
                  module_loc = Location.none;
                };
            ]
      in
      { proof with declarations }

(** Lifts the spawned lambdas of [structure], typed in [env], and adds facades for spawned
    calls of functions without one: the new structure and proof, the contracts of the
    lifted functions, and the places of the comments whose choices they took. *)
let lift_all ~env ~text ~proof_text ~comments (structure : Parsetree.structure)
    (proof : S.proof_file) =
  let typed, _, _, _, _ = Typemod.type_structure env structure in
  match spawns [] typed.str_items with
  | [] -> Ok (structure, proof, [], [])
  | found ->
      let* annotations =
        Outline.annotations ~proof_text ~structure
          ~annotations:(Annotation.of_comments comments)
          proof
      in
      let* decided =
        Result.all
          (List.map found ~f:(fun spawn ->
               let* chosen =
                 choices ~text ~comments
                   (annotations @ Annotation.of_comments comments)
                   spawn.call
               in
               Ok (spawn, chosen)))
      in
      (* A spawned function without a facade gets one, in the spawn's proof module. *)
      let facades =
        List.filter_map decided ~f:(fun (spawn, chosen) ->
            match
              (chosen, Option.bind (called_function spawn.thunk) ~f:qualid_of_longident)
            with
            | None, Some operation when not (has_task operation proof.declarations) ->
                Some (spawn.modules, operation, spawn.call.exp_loc)
            | _ -> None)
        |> List.dedup_and_sort ~compare:(fun (m, a, _) (n, b, _) ->
            let key modules q =
              List.map modules ~f:(fun m -> m.module_name) @ [ qualid_text q ]
            in
            List.compare String.compare (key m a) (key n b))
        |> List.map ~f:(fun (modules, operation, loc) ->
            let name =
              String.map (qualid_text operation) ~f:(function '.' -> '_' | c -> c)
            in
            ( modules,
              S.Proof_task
                {
                  task_name = S.mk_id ~loc (task_prefix ^ name);
                  task_operation = operation;
                } ))
      in
      (* Lambdas other than a call of a function with simple arguments, or with choices,
         are lifted; other closures are left to the spawn's translation. *)
      let lambda (spawn : spawn) =
        match spawn.thunk.exp_desc with Texp_function _ -> true | _ -> false
      in
      let to_lift =
        List.filter decided ~f:(fun (spawn, chosen) ->
            lambda spawn
            && (Option.is_some chosen || Option.is_none (called_function spawn.thunk)))
      in
      let* lifted =
        Result.all
          (List.mapi to_lift ~f:(fun i (spawn, chosen) ->
               lift ~index:(i + 1) spawn chosen))
      in
      let structure = rewrite structure lifted in
      let consumed =
        List.filter_map lifted ~f:(fun l ->
            match l.consumed with Some (Outline at) -> Some at | _ -> None)
      in
      let inline =
        List.filter_map lifted ~f:(fun l ->
            match l.consumed with Some (Inline at) -> Some at | _ -> None)
      in
      let tasks =
        List.map lifted ~f:(fun l ->
            ( l.modules,
              S.Proof_task
                {
                  task_name = S.mk_id ~loc:l.call_loc (String.capitalize l.name);
                  task_operation = Qid (S.mk_id ~loc:l.call_loc l.name);
                } ))
      in
      let* contracts =
        Result.all
          (List.map lifted ~f:(fun l ->
               let start = l.item_loc.loc_start in
               let annotation =
                 {
                   Annotation.text = l.header;
                   loc = { loc_start = start; loc_end = start; loc_ghost = true };
                   origin = Some { position = l.call_loc.loc_start; loc = l.call_loc };
                   outline = None;
                   parsed = None;
                 }
               in
               let* contract = Annotation.contract annotation in
               Ok { annotation with parsed = Some (l.clauses contract) }))
      in
      (* The steps whose code lies in a lifted lambda, which the outline's annotations
         place there. *)
      let within (l : lifted) (a : Annotation.t) =
        let at = a.loc.loc_start.pos_cnum in
        l.thunk_loc.loc_start.pos_cnum <= at && at <= l.thunk_loc.loc_end.pos_cnum
      in
      let proof = map_outlines (without_steps consumed) proof in
      let proof, lifted_outlines =
        List.fold lifted ~init:(proof, []) ~f:(fun (proof, added) l ->
            let places =
              List.filter_map annotations ~f:(fun a ->
                  match a.origin with
                  | Some origin when within l a -> Some origin.loc
                  | _ -> None)
            in
            let inside action_loc =
              List.exists places ~f:(Declaration_scope.same_place action_loc)
            in
            let steps, proof = moved_steps inside proof in
            if List.is_empty steps then (proof, added)
            else
              ( proof,
                ( l.modules,
                  {
                    S.outline_name = S.mk_id ~loc:l.call_loc l.name;
                    outline_params = None;
                    outline_contract = None;
                    outline_steps = steps;
                    outline_loc = l.call_loc;
                  } )
                :: added ))
      in
      (* A lifted function with steps is manual; Outline marks it after its binding, which
         is the lambda's place, so the mark goes where its contract is. *)
      let manual =
        List.filter_map lifted ~f:(fun l ->
            if
              List.exists lifted_outlines ~f:(fun (_, o) ->
                  String.equal o.S.outline_name.pid_str l.name)
            then
              let start = l.item_loc.loc_start in
              Some
                {
                  Annotation.text = "manual";
                  loc = { loc_start = start; loc_end = start; loc_ghost = true };
                  origin = None;
                  outline = None;
                  parsed = None;
                }
            else None)
      in
      let proof =
        List.fold
          (List.map (facades @ tasks) ~f:(fun (modules, d) -> (modules, [ d ], []))
          @ List.rev_map lifted_outlines ~f:(fun (modules, o) -> (modules, [], [ o ])))
          ~init:proof
          ~f:(fun proof (modules, added, outlines) ->
            add_at modules ~added ~outlines proof)
      in
      Ok (structure, proof, contracts @ manual, inline)
