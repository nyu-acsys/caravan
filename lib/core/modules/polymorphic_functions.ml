(** Rank-one function schemes and their source occurrence instantiations. *)

open Base

let ( let* ) result f = Result.bind result ~f

type scheme = { typ : Types.type_expr; variables : Types.type_expr list }
type restriction = { source : scheme; arguments : Types.type_expr list }

type witness = {
  parameter : int;  (** The position of the GADT witness among the parameters. *)
  interface : string;  (** The interface of the witness's implementations. *)
  members : int option list;
      (** Per variable, the witness's type parameter it is, whose dictionary it takes. *)
}
(** The witness of a function whose result types a GADT witness parameter selects. *)

type callback = {
  callback_parameter : Ident.t;
  callback_name : string;  (** The parameter's source name. *)
  callback_type : Types.type_expr;  (** The parameter's function type. *)
  callback_contract : Caravan_spec.Spec_ast.contract;
  callback_position : int;  (** The parameter's position among the function's. *)
  callback_raises : [ `Exceptions of string list | `Any ] option;
      (** What the clause says the callback may raise, if it may: the keys of declared
          exceptions, or any exception, when a clause binds it, [raises e -> ...]. *)
  callback_outer : string list;
      (** The function's parameters and implicit parameters that the clause names, which
          the callback takes after its arguments, as ghost parameters. *)
  callback_nested : callback list;
      (** The callback's own function-valued parameters, with their nested clauses. *)
}
(** A function-valued parameter with its callback contract. *)

type t = {
  id : Ident.t;
  paths : Path.t list;
  scheme : scheme;
  restriction : restriction option;
  witness : witness option;
  callbacks : callback list;
      (** The function-valued parameters, which make the worker a functor over a closure
          module. *)
  given_predicates : Caravan_spec.Spec_ast.given list;
      (** The predicates that the callers creating closures choose. *)
  contract_variables : (string * Types.type_expr) list;
      (** The type variables that its contract's given predicates and implicit parameters
          name, where the function's type does not name them. *)
  carried : Types.type_expr;
      (** A type node of its own that stands for the closure module's [Carried] type. *)
  carries : bool;
      (** Whether the function's contract names the carried value, which callers creating
          closures then pass as its first implicit argument. *)
  implicit_defaults : (string * Caravan_spec.Spec_ast.term) list;
      (** The values that callers creating closures pass for implicit parameters. *)
  parameter_names : string option list;
      (** The function's parameters, by which its defaults name them. *)
  name : string;
  closure_interface : string option;
      (** The interface of its closure modules, if not the one named after it. *)
  loc : Location.t;
}

(** The closure module parameter of a worker with callbacks. *)
let closure_parameter = "C"

(** The environment type of [callback] in a closure module. *)
let environment_type callback = "Env_" ^ callback.callback_name

(** The procedure of the closure module that a call of [callback] in [worker] runs. *)
let callback_procedure worker callback =
  Printf.sprintf "%s.%s.call_%s" worker.name closure_parameter callback.callback_name

(** The mask member of a closure module that bounds what the procedure of [callback]
    opens. *)
let mask_member callback = "mask_" ^ callback.callback_name

(** The member [member] of the closure module that [worker] takes. *)
let closure_member worker member =
  Printf.sprintf "%s.%s.%s" worker.name closure_parameter member

(** The mask member of the closure module of [worker] for [callback]. *)
let callback_mask worker callback = closure_member worker (mask_member callback)

(** The functor member of a closure module that a callback with nested callbacks is, which
    takes the closure module of their arguments. *)
let nested_member callback = "H_" ^ callback.callback_name

(** The signature of [nested_member callback], a parameterized interface of the closure
    modules' interface. *)
let nested_signature callback = "H_Signature_" ^ callback.callback_name

(** The relation of [callback]'s closure modules between the closure's environment and the
    value of its tied implicit parameter [x]. *)
let tie_member callback x = "tie_" ^ callback.callback_name ^ "_" ^ x

(** The type of the ghost value that a closure module's given predicates take. *)
let carried_type = "Carried"

(** A fresh type node to stand for a worker's carried type. *)
let fresh_carried () =
  Btype.newgenty (Tarrow (Nolabel, Predef.type_unit, Predef.type_unit, Types.commu_ok))

(** The interface of [worker]'s closure modules: that of a nested callback's arguments is
    a member of the interface of its function's closure modules. *)
let closure_interface_name worker =
  Option.value worker.closure_interface ~default:(worker.name ^ "$Callbacks")

(** The interface of [worker]'s closure modules as a member of the module at [base], which
    implements the interface it is a member of; at [worker]'s function's closure module by
    default. Outside interfaces, a nested interface is named through such a module. *)
let interface_at ?base worker =
  match worker.closure_interface with
  | None -> closure_interface_name worker
  | Some name ->
      let base =
        Option.value_or_thunk base ~default:(fun () ->
            String.rsplit2_exn worker.name ~on:'.' |> fst)
      in
      base ^ "." ^ (String.rsplit2 name ~on:'.' |> Option.value_map ~default:name ~f:snd)

(** The worker that [callback] of [worker] is, if it has nested callbacks: the functor
    member of [worker]'s closure module, over the closure module of their arguments. *)
let nested_worker worker callback =
  Option.some_if
    (not (List.is_empty callback.callback_nested))
    {
      id = callback.callback_parameter;
      paths = [];
      scheme = { typ = callback.callback_type; variables = [] };
      restriction = None;
      witness = None;
      callbacks = callback.callback_nested;
      given_predicates = [];
      contract_variables = [];
      carried = fresh_carried ();
      carries = false;
      implicit_defaults = [];
      parameter_names =
        List.map
          (Option.value_map callback.callback_contract.header ~default:[] ~f:(fun h ->
               h.Caravan_spec.Spec_ast.hd_args))
          ~f:(function Caravan_spec.Spec_ast.Lvar x -> Some x.pid_str | _ -> None);
      name =
        String.concat ~sep:"." [ worker.name; closure_parameter; nested_member callback ];
      closure_interface =
        Some (closure_interface_name worker ^ "." ^ callback.callback_name ^ "$Callbacks");
      loc = worker.loc;
    }

(** The name by which specification types denote the type variable [typ]: its own, or one
    made from its identity. *)
let identity_name typ = "caravan_variable_" ^ Int.to_string (Types.get_id typ)

let variable_name typ =
  match Types.get_desc typ with
  | Tvar (Some name) | Tunivar (Some name) -> name
  | _ -> identity_name typ

let same_variable left right = Int.equal (Types.get_id left) (Types.get_id right)
let source_arguments _ arguments = arguments

let order_by workers ~name ~location ~dependencies =
  let rec place available emitted pending =
    let ready, pending =
      List.partition_tf pending ~f:(fun worker ->
          List.for_all (dependencies worker) ~f:(Set.mem available))
    in
    match (ready, pending) with
    | [], [] -> Ok (List.rev emitted)
    | [], worker :: _ ->
        Report.unsupported (location worker) "Cyclic generic declaration workers"
    | _ :: _, _ ->
        let available =
          List.fold ready ~init:available ~f:(fun available worker ->
              Set.add available (name worker))
        in
        place available (List.rev_append ready emitted) pending
  in
  place (Set.empty (module String)) [] workers

let order workers ~dependencies =
  order_by workers
    ~name:(fun worker -> worker.name)
    ~location:(fun worker -> worker.loc)
    ~dependencies

(** Includes nongeneric variables, so enclosing lexical binders can exclude them. *)
let all_variables typ =
  let rec visit (seen, variables) typ =
    let id = Types.get_id typ in
    if Set.mem seen id then (seen, variables)
    else
      let seen = Set.add seen id in
      match Types.get_desc typ with
      | Tvar _ | Tunivar _ -> (seen, typ :: variables)
      | _ -> Btype.fold_type_expr visit (seen, variables) typ
  in
  let _, variables = visit (Set.empty (module Int), []) typ in
  List.rev variables

(** The variables of [worker] that only its function's contract names, not its type: a
    call takes their types from its choices. *)
let contract_only worker =
  let in_type = all_variables worker.scheme.typ in
  List.filter worker.contract_variables ~f:(fun (_, variable) ->
      List.mem worker.scheme.variables variable ~equal:same_variable
      && not (List.mem in_type variable ~equal:same_variable))

(** Projection selects dictionary-bearing arguments without changing source schemes. *)
let discover ?(excluded = []) ?(quantified = []) ?(additional = []) ?(expand = Fn.id)
    ?(project = source_arguments) ~at typ =
  let excluded = List.concat_map excluded ~f:all_variables in
  let unsupported () =
    Report.unsupported at "Higher-order or explicitly polymorphic function types"
  in
  let rec value (seen, variables) typ =
    let typ = expand typ in
    let id = Types.get_id typ in
    if Set.mem seen id then Ok (seen, variables)
    else
      let seen = Set.add seen id in
      match Types.get_desc typ with
      | Tvar _ ->
          let quantified =
            (Types.get_level typ = Btype.generic_level
            || List.mem quantified typ ~equal:same_variable)
            && not (List.mem excluded typ ~equal:same_variable)
          in
          Ok (seen, if quantified then typ :: variables else variables)
      | Tunivar _ -> Ok (seen, typ :: variables)
      | Tconstr (path, arguments, _) ->
          List.fold_result (project path arguments) ~init:(seen, variables) ~f:value
      | Ttuple components ->
          List.fold_result components ~init:(seen, variables)
            ~f:(fun state (_, component) -> value state component)
      | Tpoly (body, []) -> value (seen, variables) body
      | Tarrow _ | Tpoly _ | Tobject _ | Tfield _ | Tnil | Tlink _ | Tsubst _ | Tvariant _
      | Tpackage _ | Tfunctor _ ->
          unsupported ()
  in
  (* A function-valued parameter, whose contract a callback clause gives; its arguments
     may be functions too, with nested callback clauses. *)
  let rec parameter state typ =
    match Types.get_desc (expand typ) with
    | Tarrow (_, argument, result, _) ->
        let* state = parameter state argument in
        parameter state result
    | Tpoly (body, []) -> parameter state body
    | _ -> value state typ
  in
  let rec function_type state typ =
    let typ = expand typ in
    match Types.get_desc typ with
    | Tarrow (_, argument, result, _) ->
        let* state = parameter state argument in
        function_type state result
    | Tpoly (body, []) -> function_type state body
    (* An explicitly polymorphic function, as one with locally abstract types. *)
    | Tpoly (body, _ :: _) -> function_type state body
    | _ -> value state typ
  in
  let* state = function_type (Set.empty (module Int), []) typ in
  let* _, variables = List.fold_result additional ~init:state ~f:parameter in
  Ok { typ; variables = List.rev variables }

(** [typ] after [expand], without [Tpoly] wrappers: trivial ones, and those of explicitly
    polymorphic functions, whose universal variables are then the scheme's. *)
let rec monomorphic ~expand typ =
  let typ = expand typ in
  match Types.get_desc typ with Tpoly (body, _) -> monomorphic ~expand body | _ -> typ

(** Whether types agree after expansion and projection of represented arguments. *)
let same_type ?(expand = Fn.id) ?(project = source_arguments) left right =
  let mono = monomorphic ~expand in
  let rec equal seen left right =
    let left = mono left and right = mono right in
    let pair = (Types.get_id left, Types.get_id right) in
    if Types.eq_type left right || List.mem seen pair ~equal:Poly.equal then true
    else
      let seen = pair :: seen in
      match (Types.get_desc left, Types.get_desc right) with
      | Tconstr (p, xs, _), Tconstr (q, ys, _) ->
          Path.same p q && List.equal (equal seen) (project p xs) (project q ys)
      | Ttuple xs, Ttuple ys ->
          List.equal (Option.equal String.equal) (List.map xs ~f:fst) (List.map ys ~f:fst)
          && List.equal (equal seen) (List.map xs ~f:snd) (List.map ys ~f:snd)
      | Tarrow (label, a, b, _), Tarrow (label', a', b', _) ->
          Poly.equal label label' && equal seen a a' && equal seen b b'
      | _ -> false
  in
  equal [] left right

(** The types that [occurrence], an instance of [declaration], gives the type variables of
    [declaration], in their order there, matched structurally: without discovering a
    scheme, so types it does not support, as indices, may appear. *)
let instance_arguments ~declaration ~occurrence =
  let found = ref [] in
  let rec walk declared actual =
    match (Types.get_desc declared, Types.get_desc actual) with
    | (Tvar _ | Tunivar _), _ ->
        if not (List.Assoc.mem !found declared ~equal:same_variable) then
          found := (declared, actual) :: !found
    | Tpoly (declared, _), _ -> walk declared actual
    | _, Tpoly (actual, _) -> walk declared actual
    | Tarrow (_, a, b, _), Tarrow (_, a', b', _) ->
        walk a a';
        walk b b'
    | Ttuple xs, Ttuple ys when List.length xs = List.length ys ->
        List.iter2_exn xs ys ~f:(fun (_, x) (_, y) -> walk x y)
    | Tconstr (p, xs, _), Tconstr (q, ys, _)
      when Path.same p q && List.length xs = List.length ys ->
        List.iter2_exn xs ys ~f:walk
    | _ -> ()
  in
  walk declaration occurrence;
  List.rev !found

let instantiate ?(expand = Fn.id) ?(project = source_arguments) ~at scheme ~declaration
    ~occurrence =
  let mismatch () =
    Report.unsupported at "This polymorphic function occurrence or signature alias"
  in
  let mono = monomorphic ~expand in
  let equal = same_type ~expand ~project in
  (* The scheme's variables, though elaboration may have lowered their levels. *)
  let* declared =
    discover ~quantified:scheme.variables ~expand ~project ~at declaration
  in
  let* _ = discover ~expand ~project ~at occurrence in
  let* native = discover ~quantified:scheme.variables ~expand ~project ~at scheme.typ in
  let inferred =
    List.filter native.variables ~f:(fun variable ->
        List.mem scheme.variables variable ~equal:same_variable)
  in
  if List.length declared.variables <> List.length inferred then mismatch ()
  else
    let slot variables typ =
      List.findi variables ~f:(fun _ variable -> same_variable typ variable)
      |> Option.map ~f:fst
    in
    let rec aligned seen original declaration =
      let original = mono original and declaration = mono declaration in
      let pair = (Types.get_id original, Types.get_id declaration) in
      match slot inferred original with
      | Some index ->
          Option.equal Int.equal (Some index) (slot declared.variables declaration)
      | None -> (
          let contains_slot =
            List.exists (all_variables original) ~f:(fun variable ->
                Option.is_some (slot inferred variable))
          in
          if (not contains_slot) || List.mem seen pair ~equal:Poly.equal then true
          else
            let seen = pair :: seen in
            match (Types.get_desc original, Types.get_desc declaration) with
            | Tarrow (label, a, b, _), Tarrow (label', a', b', _) ->
                Poly.equal label label' && aligned seen a a' && aligned seen b b'
            | Ttuple xs, Ttuple ys ->
                List.equal (Option.equal String.equal) (List.map xs ~f:fst)
                  (List.map ys ~f:fst)
                && List.equal (aligned seen) (List.map xs ~f:snd) (List.map ys ~f:snd)
            | Tconstr (p, xs, _), Tconstr (q, ys, _) ->
                List.equal (aligned seen) (project p xs) (project q ys)
            | _ -> false)
    in
    if not (aligned [] scheme.typ declaration) then mismatch ()
    else
      let rec match_type seen bindings declaration occurrence =
        let source_occurrence = occurrence in
        let declaration = mono declaration and occurrence = mono occurrence in
        let pair = (Types.get_id declaration, Types.get_id occurrence) in
        match
          List.findi declared.variables ~f:(fun _ variable ->
              same_variable declaration variable)
        with
        | Some (slot, _) ->
            begin match List.Assoc.find bindings slot ~equal:Int.equal with
            | None -> Ok ((slot, source_occurrence) :: bindings)
            | Some previous when equal previous occurrence -> Ok bindings
            | Some _ -> mismatch ()
            end
        | None when List.mem seen pair ~equal:Poly.equal -> Ok bindings
        | None ->
            let seen = pair :: seen in
            begin match (Types.get_desc declaration, Types.get_desc occurrence) with
            | Tconstr (p, xs, _), Tconstr (q, ys, _) when Path.same p q ->
                match_list seen bindings (project p xs) (project q ys)
            | Ttuple xs, Ttuple ys
              when List.equal (Option.equal String.equal) (List.map xs ~f:fst)
                     (List.map ys ~f:fst) ->
                match_list seen bindings (List.map xs ~f:snd) (List.map ys ~f:snd)
            | Tarrow (label, a, b, _), Tarrow (label', a', b', _)
              when Poly.equal label label' ->
                let* bindings = match_type seen bindings a a' in
                match_type seen bindings b b'
            | _ when equal declaration occurrence -> Ok bindings
            | _ -> mismatch ()
            end
      and match_list seen bindings xs ys =
        match (xs, ys) with
        | [], [] -> Ok bindings
        | x :: xs, y :: ys ->
            let* bindings = match_type seen bindings x y in
            match_list seen bindings xs ys
        | [], _ :: _ | _ :: _, [] -> mismatch ()
      in
      let* bindings = match_type [] [] declaration occurrence in
      List.map scheme.variables ~f:(fun variable ->
          match slot inferred variable with
          | Some slot ->
              begin match List.Assoc.find bindings slot ~equal:Int.equal with
              | Some typ -> Ok typ
              | None -> mismatch ()
              end
          (* Lifted captures retain the lexical caller's dictionary. Their variables
             do not occur in the native arrow type matched above. *)
          | None -> Ok variable)
      |> Result.all

(** Continuation contracts may select an instance of an OCaml-generalized helper. Every
    occurrence must satisfy that instance before selecting its worker. *)
let instantiate_worker ?(expand = Fn.id) ?(project = source_arguments) ~at worker
    ~declaration ~occurrence =
  match worker.restriction with
  | None -> instantiate ~expand ~project ~at worker.scheme ~declaration ~occurrence
  | Some restriction ->
      let* arguments =
        instantiate ~expand ~project ~at restriction.source ~declaration ~occurrence
      in
      let* substitute =
        Report.expect ~at "A type argument for each variable of the helper's instance"
          (Datatypes.substitution restriction.source.variables arguments)
      in
      let restricted = List.map restriction.arguments ~f:substitute in
      if not (List.equal (same_type ~expand ~project) arguments restricted) then
        Error
          (Report.error Report.Type at
             "This call does not satisfy the helper's continuation type instance")
      else Ok (List.map worker.scheme.variables ~f:substitute)
