(** Closure specifications. Each,
    [closure stream (self : 'a t) (s : 'a Seq.t) : r = s () ...], becomes the logical
    function [stream], whose definition the translation gives from the program's closure
    values, and the function [caravan_apply_stream s ()], appended to the program, whose
    contract is the call clause given [stream self s], with the other parameters implicit,
    and whose call of [s] the translation dispatches to the producers. Calls of closures
    are calls of it. In a signature, a specification gets a member applying closures,
    [caravan_apply_stream], whose contract the specification states: a functor's body
    calls closures through its parameter's. *)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )
let apply_prefix = Closure_contract.apply_prefix

(** The prefix of the names of the functions that check the program's producers against a
    library's closure specification. *)
let conformance_prefix = "caravan_conform_"

let is_conformance name = String.is_prefix name ~prefix:conformance_prefix

(** The prefix of the names of the functions through which the program's producers that a
    library's closure specification describes establish it. *)
let produce_prefix = "caravan_produce_"

let is_produce name = String.is_prefix name ~prefix:produce_prefix

(** The functions generated for a specification: one applying closures under it, and for a
    library's, one checking the program's producers against it and one establishing it. *)
type role = Apply | Conform | Produce

type t = { owner : string option; spec : S.closure_spec; role : role }
(** A closure specification: the program's own, or one that the library module [owner]
    declares, for a function of [role]. *)

(** The name by which programs refer to the library module [id]. *)
let library_owner id =
  let name = Ident.name id in
  Option.value (String.chop_prefix name ~prefix:"Stdlib__") ~default:name

let qualified owner (spec : S.closure_spec) =
  Option.value_map owner ~default:"" ~f:(fun m ->
      String.uncapitalize (String.tr m ~target:'.' ~replacement:'_') ^ "_")
  ^ spec.closure_name.pid_str

let apply_name { owner; spec; role } =
  (match role with
    | Apply -> apply_prefix
    | Conform -> conformance_prefix
    | Produce -> produce_prefix)
  ^ qualified owner spec

(** The logical function stating that a closure is one of the program's producers that the
    library module [owner]'s specification describes, given the other parameters as the
    captured values. *)
let describes_name owner spec = "caravan_describes_" ^ qualified owner spec

let is_describes name = String.is_prefix name ~prefix:"caravan_describes_"

(** Whether [name] is a function applying closures under a specification. *)
let is_apply name = String.is_prefix name ~prefix:apply_prefix

(** Whether [name] is one of the functions generated for a specification. *)
let is_generated name = is_apply name || is_conformance name || is_produce name

let closure_parameter = Closure_contract.closure_parameter
let header = Closure_contract.header
let arguments = Closure_contract.arguments

(** The program's function applying the closure, at the place [at] after the program: a
    stub, whose contract is assumed, for a library's specification. *)
let definition ?name ~(at : Location.t) ({ owner; spec; role } as declared) =
  let closure = (header spec).hd_name.pid_str in
  let parameter (x, typ) =
    Ast_helper.Pat.constraint_ ~loc:at
      (Ast_helper.Pat.var ~loc:at (Location.mkloc x.S.pid_str at))
      (Source_core.core_type ~at typ)
  in
  let argument x =
    if String.equal x "()" then
      Ast_helper.Pat.construct ~loc:at (Location.mkloc (Longident.Lident "()") at) None
    else Ast_helper.Pat.var ~loc:at (Location.mkloc x at)
  in
  let value x =
    if String.equal x "()" then
      Ast_helper.Exp.construct ~loc:at (Location.mkloc (Longident.Lident "()") at) None
    else Ast_helper.Exp.ident ~loc:at (Location.mkloc (Longident.Lident x) at)
  in
  (* Errors of the body, the conformance of the producers, are the call clause's; a
     library's lies in another file, whose positions would collide with the program's. *)
  let clause =
    if Option.is_some owner then at
    else { (header spec).hd_name.pid_loc with loc_end = spec.closure_loc.loc_end }
  in
  let body =
    match role with
    | Produce -> value closure
    | Apply | Conform ->
        Ast_helper.Exp.apply ~loc:clause (value closure)
          (List.map (arguments spec) ~f:(fun x -> (Asttypes.Nolabel, value x)))
  in
  let closure_parameter, others = closure_parameter spec in
  let function_ =
    Ast_helper.Exp.function_ ~loc:clause
      (List.map
         (parameter closure_parameter
         ::
         (match role with
         | Produce -> List.map others ~f:parameter
         | Apply | Conform -> List.map (arguments spec) ~f:argument))
         ~f:(fun pattern ->
           {
             Parsetree.pparam_loc = at;
             pparam_desc = Pparam_val (Nolabel, None, pattern);
           }))
      None (Pfunction_body body)
  in
  Ast_helper.Str.value ~loc:at Nonrecursive
    [
      Ast_helper.Vb.mk ~loc:clause
        ~attrs:
          (if Option.is_none owner || Poly.equal role Conform then []
           else
             [
               Ast_helper.Attr.mk
                 (Location.mknoloc Library_functors.stub_attribute)
                 (Parsetree.PStr []);
             ])
        (Ast_helper.Pat.var ~loc:at
           (Location.mkloc (Option.value name ~default:(apply_name declared)) at))
        function_;
    ]

(** The contract of the function applying the closure: the call clause, given that the
    closure satisfies the specification. *)
let apply_contract ({ owner; spec; _ } as declared) =
  let holds =
    match owner with
    | None -> S.Qid spec.closure_name
    | Some m ->
        let loc = spec.closure_name.pid_loc in
        let modules = String.split m ~on:'.' in
        let owner =
          List.fold (List.tl_exn modules)
            ~init:(S.Qid (S.mk_id ~loc (List.hd_exn modules)))
            ~f:(fun owner name -> S.Qdot (owner, S.mk_id ~loc name))
        in
        S.Qdot (owner, spec.closure_name)
  in
  Closure_contract.apply ~name:(apply_name declared) ~holds spec

let names parameters = List.map parameters ~f:(fun (x, _) -> x.S.pid_str)

(** The library specification [spec] of [owner] applied to [parameters], each a name. *)
let library_holds owner (spec : S.closure_spec) parameters =
  String.concat ~sep:" " ((owner ^ "." ^ spec.closure_name.pid_str) :: parameters)

(** [describes] applied to the closure and the others, given by [name]. *)
let describes_term owner (spec : S.closure_spec) name =
  let (closure, _), others = closure_parameter spec in
  String.concat ~sep:" "
    (describes_name owner spec :: List.map (names others @ [ closure.S.pid_str ]) ~f:name)

(** The contract of the function establishing a library's specification for a producer it
    describes: the producer is its captured values' instance, which the program's
    conformance check justifies. *)
let produce_text owner (spec : S.closure_spec) =
  let (closure, _), others = closure_parameter spec in
  let result = "caravan_result" in
  Printf.sprintf "%s = %s %s\nrequires %s\nensures %s === %s && %s\nopens {}" result
    (apply_name { owner = Some owner; spec; role = Produce })
    (String.concat ~sep:" " (closure.pid_str :: names others))
    (describes_term (Some owner) spec Fn.id)
    result closure.pid_str
    (library_holds owner spec
       (List.map (names spec.closure_params) ~f:(fun x ->
            if String.equal x closure.pid_str then result else x)))

(** [structure] and [proof] with the closure specifications of [proof] and [imported],
    those of library modules by their names, and the contracts of the functions applying
    closures. [text] is the program's. *)
let desugar ?(imported = []) ~text (structure : Parsetree.structure)
    (proof : S.proof_file) =
  let declared =
    List.map proof.closures ~f:(fun spec -> { owner = None; spec; role = Apply })
    @ List.concat_map imported ~f:(fun (owner, spec) ->
        List.map [ Apply; Conform; Produce ] ~f:(fun role ->
            { owner = Some owner; spec; role }))
  in
  match (declared, List.last structure) with
  | [], _ | _, None -> Ok (structure, proof, [])
  | declared, Some last ->
      let* () =
        Result.all_unit
          (List.map declared ~f:(fun { spec; _ } ->
               match spec.closure_contract.header with
               | Some h
                 when List.exists spec.closure_params ~f:(fun (x, _) ->
                          String.equal x.S.pid_str h.hd_name.pid_str) ->
                   Ok ()
               | _ ->
                   Error
                     (Report.error Type spec.closure_name.pid_loc
                        "A closure specification's call clause applies its last parameter")))
      in
      let past = { last.pstr_loc.loc_end with pos_cnum = String.length text } in
      let place offset =
        let at = { past with pos_cnum = past.pos_cnum + offset } in
        {
          Location.loc_start = at;
          loc_end = { at with pos_cnum = at.pos_cnum + 1 };
          loc_ghost = true;
        }
      in
      let placed = List.mapi declared ~f:(fun i declared -> (place (2 * i), declared)) in
      let definitions =
        List.map placed ~f:(fun (at, declared) -> definition ~at declared)
      in
      let contract ((at : Location.t), declared) =
        let start = at.loc_end in
        let h = header declared.spec in
        let text =
          Printf.sprintf "%s = %s %s"
            (String.concat ~sep:", "
               (List.map h.hd_ret ~f:(function S.Lvar x -> x.pid_str | _ -> "_")))
            (apply_name declared)
            (String.concat ~sep:" "
               ((fst (fst (closure_parameter declared.spec))).S.pid_str
              :: arguments declared.spec))
        in
        let annotation text parsed =
          {
            Annotation.text;
            loc = { loc_start = start; loc_end = start; loc_ghost = true };
            origin = None;
            outline = None;
            parsed;
          }
        in
        match (declared.role, declared.owner) with
        | Produce, Some owner ->
            let unparsed = annotation (produce_text owner declared.spec) None in
            Result.map (Annotation.contract unparsed) ~f:(fun parsed ->
                { unparsed with parsed = Some parsed })
        | _ -> Ok (annotation text (Some (apply_contract declared)))
      in
      let* contracts = Result.all (List.map placed ~f:contract) in
      (* A library's specification is the library's predicate; the program's own, and
         which of its producers a library's describes, are defined by the translation from
         its closure values. *)
      let described =
        List.map imported ~f:(fun (owner, spec) ->
            let closure, others = closure_parameter spec in
            {
              spec with
              closure_name =
                S.mk_id ~loc:spec.closure_name.pid_loc (describes_name (Some owner) spec);
              closure_params = others @ [ closure ];
            })
      in
      let functions =
        List.map (proof.closures @ described) ~f:(fun spec ->
            S.Proof_function
              {
                function_name = spec.closure_name;
                function_params = spec.closure_params;
                function_result =
                  PTtyapp (Qid (S.mk_id ~loc:spec.closure_name.pid_loc "bool"), []);
                function_recursive = false;
                function_variant = [];
                function_body = S.mk_term Ttrue spec.closure_loc;
              })
      in
      Ok
        ( structure @ definitions,
          { proof with declarations = functions @ proof.declarations },
          contracts )

(** The path [path] as written in a program. *)
let rec longident (path : Path.t) =
  match path with
  | Pident id -> (
      let name = Ident.name id in
      match String.chop_prefix name ~prefix:"Stdlib__" with
      | Some m ->
          Some
            (Longident.Ldot
               (Location.mknoloc (Longident.Lident "Stdlib"), Location.mknoloc m))
      | None -> Some (Longident.Lident name))
  | Pdot (p, s) ->
      Option.map (longident p) ~f:(fun p ->
          Longident.Ldot (Location.mknoloc p, Location.mknoloc s))
  | Papply _ | Pextra_ty _ -> None

(** The compiler type [typ] as written; a variable without a name is named by its id. *)
let rec written ~at (typ : Types.type_expr) =
  match Types.get_desc typ with
  | Tvar name ->
      Some
        (Ast_helper.Typ.var ~loc:at
           (Option.value name ~default:("caravan_" ^ Int.to_string (Types.get_id typ))))
  | Tconstr (path, arguments, _) ->
      Option.map2 (longident path)
        (Option.all (List.map arguments ~f:(written ~at)))
        ~f:(fun lid arguments ->
          Ast_helper.Typ.constr ~loc:at (Location.mkloc lid at) arguments)
  | Tarrow (Nolabel, a, b, _) ->
      Option.map2 (written ~at a) (written ~at b) ~f:(fun a b ->
          Ast_helper.Typ.arrow ~loc:at Nolabel a b)
  | Ttuple components ->
      Option.map
        (Option.all (List.map components ~f:(fun (_, t) -> written ~at t)))
        ~f:(fun components ->
          Ast_helper.Typ.tuple ~loc:at (List.map components ~f:(fun t -> (None, t))))
  | Tpoly (t, []) -> written ~at t
  | _ -> None

(** [typ] with the variables [parameters] replaced by [arguments]. *)
let instantiated ~parameters ~arguments (typ : Parsetree.core_type) =
  let bound =
    List.filter_map (List.zip_exn parameters arguments) ~f:(fun (parameter, argument) ->
        match parameter.Parsetree.ptyp_desc with
        | Ptyp_var name -> Some (name, argument)
        | _ -> None)
  in
  let typ_ (mapper : Ast_mapper.mapper) (t : Parsetree.core_type) =
    match t.ptyp_desc with
    | Ptyp_var name ->
        Option.value (List.Assoc.find bound name ~equal:String.equal) ~default:t
    | _ -> Ast_mapper.default_mapper.typ mapper t
  in
  let mapper = { Ast_mapper.default_mapper with typ = typ_ } in
  mapper.typ mapper typ

(** The function type that the type [typ] stands for, through the declarations [locals] of
    the signature, those of the module [own] among them, and [env]. *)
let rec function_type ~env ~own ~locals (typ : Parsetree.core_type) =
  match typ.ptyp_desc with
  | Ptyp_arrow _ -> Some typ
  | Ptyp_constr ({ txt; loc }, arguments) -> (
      let local =
        match txt with
        | Lident name -> Some name
        | Ldot ({ txt = Lident m; _ }, { txt = name; _ })
          when Option.exists own ~f:(String.equal m) ->
            Some name
        | _ -> None
      in
      match
        Option.bind local ~f:(fun name ->
            List.find locals ~f:(fun (d : Parsetree.type_declaration) ->
                String.equal d.ptype_name.txt name))
      with
      | Some { ptype_params; ptype_manifest = Some manifest; _ }
        when List.length ptype_params = List.length arguments ->
          function_type ~env ~own ~locals
            (instantiated ~parameters:(List.map ptype_params ~f:fst) ~arguments manifest)
      | Some _ -> None
      | None -> (
          match Env.find_type_by_name txt env with
          | _, { type_params; type_manifest = Some manifest; _ }
            when List.length type_params = List.length arguments ->
              Option.bind
                (Option.both
                   (Option.all (List.map type_params ~f:(written ~at:loc)))
                   (written ~at:loc manifest))
                ~f:(fun (parameters, manifest) ->
                  function_type ~env ~own ~locals
                    (instantiated ~parameters ~arguments manifest))
          | _ -> None
          | exception Stdlib.Not_found -> None))
  | _ -> None

(** [typ] with the types of the module [own] named as within it. *)
let unqualified ~own (typ : Parsetree.core_type) =
  let typ_ (mapper : Ast_mapper.mapper) (t : Parsetree.core_type) =
    let t = Ast_mapper.default_mapper.typ mapper t in
    match (t.ptyp_desc, own) with
    | Ptyp_constr ({ txt = Ldot ({ txt = Lident m; _ }, name); loc }, arguments), Some own
      when String.equal m own ->
        { t with ptyp_desc = Ptyp_constr ({ txt = Lident name.txt; loc }, arguments) }
    | _ -> t
  in
  let mapper = { Ast_mapper.default_mapper with typ = typ_ } in
  mapper.typ mapper typ

(** The type declarations that [visit] reaches with an iterator. *)
let declarations visit =
  let found = ref [] in
  let iterator =
    {
      Ast_iterator.default_iterator with
      type_declaration =
        (fun iterator d ->
          found := d :: !found;
          Ast_iterator.default_iterator.type_declaration iterator d);
    }
  in
  visit iterator;
  !found

(** The member applying closures under the closure specification [annotation] states, at
    its place, if its closure is of a function type, through [locals], those of the module
    [own] among them, and [env]; an error otherwise if [required]. *)
let member ~env ~own ~locals ~required (annotation : Annotation.t) =
  let* spec = Annotation.closure annotation in
  let at = { annotation.loc with loc_end = annotation.loc.loc_start; loc_ghost = true } in
  let (_, closure_type), _ = closure_parameter spec in
  let written = unqualified ~own (Source_core.core_type ~at closure_type) in
  (* The call clause's arguments, and its result. *)
  let rec split n (typ : Parsetree.core_type) =
    if n = 0 then Some ([], typ)
    else
      match
        Option.map (function_type ~env ~own ~locals typ) ~f:(fun t -> t.ptyp_desc)
      with
      | Some (Ptyp_arrow (Nolabel, argument, result)) ->
          Option.map
            (split (n - 1) result)
            ~f:(fun (arguments, result) -> (argument :: arguments, result))
      | _ -> None
  in
  match split (List.length (arguments spec)) written with
  | None when required ->
      Report.unsupported spec.closure_name.pid_loc
        "A closure specification in a module type whose closure is not of a function type"
  | None -> Ok None
  | Some (arguments, result) ->
      let typ =
        List.fold_right (written :: arguments) ~init:result ~f:(fun argument result ->
            Ast_helper.Typ.arrow ~loc:at Nolabel argument result)
      in
      Ok
        (Some
           (Ast_helper.Sig.value ~loc:at
              (Ast_helper.Val.mk ~loc:at
                 (Location.mkloc (apply_prefix ^ spec.closure_name.pid_str) at)
                 typ)))

(** [items], within [within], with a member applying closures right before each closure
    specification among [comments] between them, and the comments stating the members'
    contracts. *)
let members ~env ~own ~locals ~required ~within ~comments (items : Parsetree.signature) =
  let between (loc : Location.t) =
    within loc
    && not
         (List.exists items ~f:(fun item ->
              item.Parsetree.psig_loc.loc_start.pos_cnum <= loc.loc_start.pos_cnum
              && loc.loc_end.pos_cnum <= item.psig_loc.loc_end.pos_cnum))
  in
  let* placed =
    List.filter (Annotation.of_comments comments) ~f:(fun annotation ->
        Poly.equal (Annotation.kind annotation) Closure && between annotation.loc)
    |> List.map ~f:(fun (annotation : Annotation.t) ->
        Result.map
          (member ~env ~own ~locals ~required annotation)
          ~f:
            (Option.map ~f:(fun member ->
                 ( annotation.loc,
                   member,
                   ("@" ^ Closure_contract.applying annotation.text, annotation.loc) ))))
    |> Result.all
  in
  let placed = List.filter_opt placed in
  let before (item : Parsetree.signature_item) ((loc : Location.t), _, _) =
    loc.loc_end.pos_cnum <= item.psig_loc.loc_start.pos_cnum
  in
  let rec place placed = function
    | [] -> List.map placed ~f:(fun (_, member, _) -> member)
    | item :: rest ->
        let here, later = List.partition_tf placed ~f:(before item) in
        List.map here ~f:(fun (_, member, _) -> member) @ (item :: place later rest)
  in
  Ok (place placed items, List.map placed ~f:(fun (_, _, comment) -> comment))

(** [interface] of the library [own] with members applying closures under its closure
    specifications whose closures are of monomorphic function types. A specification that
    does not parse is reported where the program uses the library's. *)
let library_members ~env ~own (interface : Source_core.interface) =
  let locals =
    declarations (fun iterator ->
        List.iter interface.signature ~f:(iterator.signature_item iterator))
  in
  match
    members ~env ~own:(Some own) ~locals ~required:false
      ~within:(fun _ -> true)
      ~comments:interface.interface_comments interface.signature
  with
  | Ok (signature, comments) ->
      {
        interface with
        signature;
        interface_comments = interface.interface_comments @ comments;
      }
  | Error _ -> interface

(** [structure] with, in each of its modules [M] given by a structure, a member applying
    closures right before each closure specification of [M] among [comments], a stub as a
    library's is; the comments stating the members' contracts; the specifications, by
    their modules, which the program's producers establish as libraries' are; and the
    abstract invariants of those modules, as an interface's are. *)
let module_members ~comments (structure : Parsetree.structure) =
  let annotations = Annotation.of_comments comments in
  let specification (m : Parsetree.module_binding) items =
    let within (loc : Location.t) =
      m.pmb_expr.pmod_loc.loc_start.pos_cnum <= loc.loc_start.pos_cnum
      && loc.loc_end.pos_cnum <= m.pmb_expr.pmod_loc.loc_end.pos_cnum
      && not
           (List.exists items ~f:(fun (item : Parsetree.structure_item) ->
                item.pstr_loc.loc_start.pos_cnum <= loc.loc_start.pos_cnum
                && loc.loc_end.pos_cnum <= item.pstr_loc.loc_end.pos_cnum))
    in
    List.filter annotations ~f:(fun annotation ->
        within annotation.loc
        && (Poly.equal (Annotation.kind annotation) Closure
           || Annotation.invariant_declaration annotation))
  in
  let member owner (annotation : Annotation.t) =
    let* spec = Annotation.closure annotation in
    let at =
      { annotation.loc with loc_end = annotation.loc.loc_start; loc_ghost = true }
    in
    let member =
      definition
        ~name:(apply_prefix ^ spec.closure_name.pid_str)
        ~at
        { owner = Some owner; spec; role = Apply }
    in
    Ok
      ( annotation.loc,
        member,
        ("@" ^ Closure_contract.applying annotation.text, annotation.loc),
        (owner, spec) )
  in
  let before (item : Parsetree.structure_item) ((loc : Location.t), _, _, _) =
    loc.loc_end.pos_cnum <= item.pstr_loc.loc_start.pos_cnum
  in
  let rec place placed = function
    | [] -> List.map placed ~f:(fun (_, member, _, _) -> member)
    | item :: rest ->
        let here, later = List.partition_tf placed ~f:(before item) in
        List.map here ~f:(fun (_, member, _, _) -> member) @ (item :: place later rest)
  in
  (* The modules given by structures, nested ones by their paths from the program. *)
  let rec items path structure =
    let* modules = Result.all (List.map structure ~f:(module_ path)) in
    Ok
      ( List.map modules ~f:(fun (item, _, _, _) -> item),
        List.concat_map modules ~f:(fun (_, comments, _, _) -> comments),
        List.concat_map modules ~f:(fun (_, _, imported, _) -> imported),
        List.concat_map modules ~f:(fun (_, _, _, invariants) -> invariants) )
  and module_ path (item : Parsetree.structure_item) =
    match item.pstr_desc with
    | Pstr_module ({ pmb_name = { txt = Some name; _ }; pmb_expr; _ } as m) ->
        begin match pmb_expr.pmod_desc with
        | Pmod_structure structure ->
            let owner = String.concat ~sep:"." (path @ [ name ]) in
            let* structure, comments, imported, invariants =
              items (path @ [ name ]) structure
            in
            let specifications, own_invariants =
              List.partition_tf (specification m structure) ~f:(fun annotation ->
                  Poly.equal (Annotation.kind annotation) Closure)
            in
            let* placed, own_invariants =
              if List.is_empty specifications then Ok ([], [])
              else
                let* placed = Result.all (List.map specifications ~f:(member owner)) in
                let* own_invariants =
                  Result.all (List.map own_invariants ~f:Annotation.predicate)
                in
                Ok (placed, own_invariants)
            in
            Ok
              ( {
                  item with
                  pstr_desc =
                    Pstr_module
                      {
                        m with
                        pmb_expr =
                          {
                            pmb_expr with
                            pmod_desc = Pmod_structure (place placed structure);
                          };
                      };
                },
                comments @ List.map placed ~f:(fun (_, _, comment, _) -> comment),
                imported @ List.map placed ~f:(fun (_, _, _, imported) -> imported),
                invariants
                @ if List.is_empty own_invariants then [] else [ (owner, own_invariants) ]
              )
        | _ -> Ok (item, [], [], [])
        end
    | _ -> Ok (item, [], [], [])
  in
  (* A functor's body is not a module of the program: its specifications have no owner. *)
  let bodies = ref [] and signatures = ref [] in
  let module_type (iterator : Ast_iterator.iterator) (mty : Parsetree.module_type) =
    begin match mty.pmty_desc with
    | Pmty_signature _ -> signatures := mty.pmty_loc :: !signatures
    | _ -> ()
    end;
    Ast_iterator.default_iterator.module_type iterator mty
  in
  let module_expr (iterator : Ast_iterator.iterator) (m : Parsetree.module_expr) =
    begin match m.pmod_desc with
    | Pmod_functor (_, body) -> bodies := body.pmod_loc :: !bodies
    | _ -> ()
    end;
    Ast_iterator.default_iterator.module_expr iterator m
  in
  let iterator = { Ast_iterator.default_iterator with module_expr; module_type } in
  iterator.structure iterator structure;
  let inside (annotation : Annotation.t) (loc : Location.t) =
    loc.loc_start.pos_cnum <= annotation.loc.loc_start.pos_cnum
    && annotation.loc.loc_end.pos_cnum <= loc.loc_end.pos_cnum
  in
  let in_body annotation =
    Poly.equal (Annotation.kind annotation) Closure
    && List.exists !bodies ~f:(inside annotation)
    && not (List.exists !signatures ~f:(inside annotation))
  in
  match List.find annotations ~f:in_body with
  | Some annotation ->
      Report.unsupported annotation.loc "A closure specification in a functor's body"
  | None -> items [] structure

(** [proof] with the abstract [invariants] of each module, by its path, in its proof
    block. *)
let with_invariants invariants (proof : S.proof_file) =
  let rec add declarations (path, predicates) =
    match path with
    | [] -> List.map predicates ~f:(fun p -> S.Proof_predicate p) @ declarations
    | name :: rest ->
        let found = ref false in
        let declarations =
          List.map declarations ~f:(function
            | S.Proof_module m when String.equal m.module_name.pid_str name ->
                found := true;
                S.Proof_module
                  {
                    m with
                    module_declarations = add m.module_declarations (rest, predicates);
                  }
            | declaration -> declaration)
        in
        if !found then declarations
        else
          let at =
            Option.value_map (List.hd predicates) ~default:Location.none ~f:(fun p ->
                p.S.pred_name.pid_loc)
          in
          declarations
          @ [
              S.Proof_module
                {
                  module_name = S.mk_id ~loc:at name;
                  module_parameters = [];
                  module_declarations = add [] (rest, predicates);
                  module_outlines = [];
                  module_loc = at;
                };
            ]
  in
  {
    proof with
    declarations =
      List.fold invariants ~init:proof.declarations
        ~f:(fun declarations (owner, predicates) ->
          add declarations (String.split owner ~on:'.', predicates));
  }

(** [structure], whose comments are [comments], with members applying closures under the
    closure specifications of its module types, and the comments stating their contracts.
*)
let program_members ~env ~comments (structure : Parsetree.structure) =
  let locals = declarations (fun iterator -> iterator.structure iterator structure) in
  let added = ref [] and errors = ref [] in
  let module_type (mapper : Ast_mapper.mapper) (mty : Parsetree.module_type) =
    let mty = Ast_mapper.default_mapper.module_type mapper mty in
    match mty.pmty_desc with
    | Pmty_signature items -> begin
        let within (loc : Location.t) =
          mty.pmty_loc.loc_start.pos_cnum <= loc.loc_start.pos_cnum
          && loc.loc_end.pos_cnum <= mty.pmty_loc.loc_end.pos_cnum
        in
        match members ~env ~own:None ~locals ~required:true ~within ~comments items with
        | Ok (items, comments) ->
            added := comments @ !added;
            { mty with pmty_desc = Pmty_signature items }
        | Error error ->
            errors := error :: !errors;
            mty
      end
    | _ -> mty
  in
  let mapper = { Ast_mapper.default_mapper with module_type } in
  let structure = mapper.structure mapper structure in
  match List.last !errors with Some error -> Error error | None -> Ok (structure, !added)

(** [error], a compiler's, with a missing member applying closures told as the missing
    closure specification. *)
let explained (error : Report.error) =
  let pattern = "The value " ^ apply_prefix in
  match String.substr_index error.message ~pattern with
  | None -> error
  | Some at ->
      let rest = String.drop_prefix error.message (at + String.length pattern) in
      let name = List.hd_exn (String.split rest ~on:' ') in
      {
        error with
        message =
          Printf.sprintf
            "This module argument declares no closure specification %s, which its \
             parameter's interface does"
            name;
        related = [];
      }
