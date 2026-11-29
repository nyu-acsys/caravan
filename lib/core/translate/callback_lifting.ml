(** The contracts of lambdas passed for callback parameters: the callback clause with the
    caller's choices of the given predicates in place of their applications. *)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )

(** The path of the function lifted from the lambda at [at], by which its call site finds
    it. *)
let lambda_path (at : Location.t) =
  Path.Pident
    (Ident.create_persistent
       (Printf.sprintf "caravan$lambda$%s$%d" at.loc_start.pos_fname at.loc_start.pos_cnum))

(** The choices of the call at [at], if a proof outline makes them. *)
let choices (annotations : Annotation.t list) ~(at : Location.t) =
  let at_call (a : Annotation.t) =
    Poly.equal (Annotation.kind a) Annotation.Choices
    && Option.exists a.outline ~f:(fun outline ->
        Option.exists outline.target ~f:(fun target -> Poly.equal target at))
  in
  match List.filter annotations ~f:at_call with
  | [] -> Ok None
  | [ a ] -> Result.map (Annotation.callback_choices a) ~f:Option.some
  | _ :: a :: _ -> Error (Report.error Type a.loc "A call has at most one set of choices")

(** [t] with each application of a chosen predicate, [inv f t1 ... tn] with the callback
    parameters [parameters] first, replaced by the choice's body for [t1 ... tn]. *)
let substitute_choices ~parameters (choices : S.callback_choice list) (t : S.term) =
  let rec spine (t : S.term) arguments =
    match t.term_desc with
    | Tapply (f, a) -> spine f (a :: arguments)
    | Tvar (Qid id) -> Some (id, arguments)
    | _ -> None
  in
  let replace (t : S.term) =
    match spine t [] with
    | Some (id, arguments) -> (
        match
          List.find choices ~f:(fun c -> String.equal c.S.choice_name.pid_str id.pid_str)
        with
        | Some choice
          when List.length arguments
               = List.length parameters + List.length choice.choice_params ->
            let arguments = List.drop arguments (List.length parameters) in
            let bindings =
              List.filter_map (List.zip_exn choice.choice_params arguments)
                ~f:(fun (p, a) ->
                  match p.S.pat_desc with Pid x -> Some (x.pid_str, a) | _ -> None)
            in
            S.map_term
              (fun (u : S.term) ->
                match u.term_desc with
                | Tvar (Qid x) -> (
                    match List.Assoc.find bindings x.pid_str ~equal:String.equal with
                    | Some a -> a
                    | None -> u)
                | _ -> u)
              choice.choice_body
        | _ -> t)
    | None -> t
  in
  (* Only maximal applications: a head with its environments and arguments. *)
  let rec walk (t : S.term) =
    match spine t [] with
    | Some _ when not (phys_equal (replace t) t) -> replace t
    | _ -> (
        match t.term_desc with
        | Tapply (f, a) -> { t with term_desc = Tapply (walk f, walk a) }
        | _ -> S.map_term_children walk t)
  in
  walk t

(** The specification type that denotes [typ]. *)
let rec pty_of_type ~at (typ : Types.type_expr) : S.pty =
  match Types.get_desc typ with
  | Tvar _ | Tunivar _ ->
      PTtyvar (S.mk_id ~loc:at (Polymorphic_functions.variable_name typ))
  | Tconstr (path, arguments, _) ->
      let names = String.split (Path.name path) ~on:'.' in
      let qualid =
        match names with
        | [] -> S.Qid (S.mk_id ~loc:at (Path.name path))
        | first :: rest ->
            List.fold rest
              ~init:(S.Qid (S.mk_id ~loc:at first))
              ~f:(fun q name -> S.Qdot (q, S.mk_id ~loc:at name))
      in
      PTtyapp (qualid, List.map arguments ~f:(pty_of_type ~at))
  | Ttuple components ->
      PTtuple (List.map components ~f:(fun (_, component) -> pty_of_type ~at component))
  | Tarrow (_, argument, result, _) ->
      PTarrow (pty_of_type ~at argument, pty_of_type ~at result)
  | Tpoly (typ, []) -> pty_of_type ~at typ
  | _ -> PTtyany

(** [pty] with its type variables replaced by [bindings]. *)
let rec substitute_type bindings (pty : S.pty) : S.pty =
  match pty with
  | PTtyvar id -> (
      match List.Assoc.find bindings id.pid_str ~equal:String.equal with
      | Some replacement -> replacement
      | None -> pty)
  | PTtyapp (q, arguments) -> PTtyapp (q, List.map arguments ~f:(substitute_type bindings))
  | PTtuple components -> PTtuple (List.map components ~f:(substitute_type bindings))
  | PTarrow (a, b) -> PTarrow (substitute_type bindings a, substitute_type bindings b)
  | PTtyany | PTvariant _ -> pty

(** The names of a function's parameters [params] and the implicit parameters that its
    [contract] declares that the callback [clause] uses, and the clause with them as its
    first implicit parameters, which the function passes: they denote its values at the
    callback's call. *)
let outer_names ~(contract : S.contract option) ~(params : Typedtree.function_param list)
    (clause : S.contract) =
  let header = Option.bind contract ~f:(fun c -> c.S.header) in
  let callbacks =
    Option.value_map contract ~default:[] ~f:(fun c ->
        List.map (S.callback_parameters c) ~f:(fun p -> p.S.pid_str))
  in
  let bound_by_clause =
    Option.value_map clause.header ~default:[] ~f:(fun h ->
        List.filter_map h.S.hd_args ~f:(function
          | S.Lvar id | Lghost (id, _) -> Some id.pid_str
          | _ -> None))
  in
  let parameters =
    List.filter_map params ~f:(fun p ->
        match p.Typedtree.fp_kind with
        | Tparam_pat { pat_desc = Tpat_var (x, _, _); pat_type; pat_loc; _ } ->
            Some (Ident.name x, `Parameter (pat_type, pat_loc))
        | _ -> None)
  in
  let implicit =
    Option.value_map header ~default:[] ~f:(fun h ->
        List.map h.S.hd_implicit ~f:(fun p -> (p.S.implicit_name.pid_str, `Implicit p)))
  in
  let terms =
    clause.requires @ clause.ensures @ clause.atomic_requires @ clause.atomic_ensures
    @ List.filter_map clause.raises ~f:snd
  in
  let used =
    List.filter (parameters @ implicit) ~f:(fun (x, _) ->
        (not (List.mem callbacks x ~equal:String.equal))
        && (not (List.mem bound_by_clause x ~equal:String.equal))
        && List.exists terms ~f:(S.mentions x))
    |> List.dedup_and_sort ~compare:(fun (x, _) (y, _) -> String.compare x y)
  in
  let* declarations =
    Result.all
      (List.map used ~f:(fun (x, origin) ->
           match origin with
           | `Parameter (typ, at) ->
               Ok
                 {
                   S.implicit_name = S.mk_id ~loc:at x;
                   implicit_type = Some (pty_of_type ~at typ);
                   implicit_default = None;
                 }
           | `Implicit (p : S.implicit_param) -> (
               match p.implicit_type with
               | Some _ -> Ok { p with implicit_default = None }
               | None ->
                   Error
                     (Report.error Type p.implicit_name.pid_loc
                        (Printf.sprintf
                           "A callback clause uses the implicit parameter %s; give its \
                            type, as [%s [@implicit] : t]"
                           x x)))))
  in
  let clause =
    {
      clause with
      header =
        Option.map clause.header ~f:(fun h ->
            { h with S.hd_implicit = declarations @ h.hd_implicit });
    }
  in
  Ok (List.map used ~f:fst, clause)

(** The implicit names of [clause]'s preconditions that are arguments of given predicates,
    with the declared types of those parameters under [bindings] of the callee's type
    variables. *)
let implicit_declarations ~parameters ~(given : S.given list) ~bindings
    (clause : S.contract) =
  let rec spine (t : S.term) arguments =
    match t.term_desc with
    | Tapply (f, a) -> spine f (a :: arguments)
    | Tvar (Qid id) -> Some (id, arguments)
    | _ -> None
  in
  let bound =
    Option.value_map clause.header ~default:[] ~f:(fun h ->
        List.filter_map h.S.hd_args ~f:(function
          | S.Lvar id | Lghost (id, _) -> Some id.pid_str
          | _ -> None)
        @ List.map h.S.hd_implicit ~f:(fun p -> p.S.implicit_name.pid_str))
  in
  let found = ref [] in
  let visit (t : S.term) =
    (match spine t [] with
    | Some (id, arguments) -> (
        match
          List.find given ~f:(fun g -> String.equal g.S.given_name.pid_str id.pid_str)
        with
        | Some declaration ->
            List.iteri
              (List.drop arguments (List.length parameters))
              ~f:(fun i a ->
                match (a.S.term_desc, List.nth declaration.given_params i) with
                | Tvar (Qid x), Some (_, pty)
                  when (not (List.Assoc.mem !found x.pid_str ~equal:String.equal))
                       && not (List.mem bound x.pid_str ~equal:String.equal) ->
                    found := (x.pid_str, (x, substitute_type bindings pty)) :: !found
                | _ -> ())
        | None -> ())
    | None -> ());
    t
  in
  List.iter (clause.requires @ clause.atomic_requires) ~f:(fun t ->
      ignore (S.map_term visit t));
  List.rev_map !found ~f:snd

(** The contract of the lambda lifted to [name] for the callback clause [clause], its
    captured variables [captured] first. *)
let lifted_contract ~name ~captured ~parameters ~given ~bindings
    ~(choices : S.callback_choices) (clause : S.contract) =
  let implicit = implicit_declarations ~parameters ~given ~bindings clause in
  (* The clause's types, as the call instantiates the callee's type variables. *)
  let instantiate =
    S.map_term (fun (t : S.term) ->
        match t.term_desc with
        | Tquant (q, binders, triggers, body) ->
            {
              t with
              term_desc =
                Tquant
                  ( q,
                    List.map binders ~f:(fun (x, ty) ->
                        (x, Option.map ty ~f:(substitute_type bindings))),
                    triggers,
                    body );
            }
        | Tcast (inner, ty) ->
            { t with term_desc = Tcast (inner, substitute_type bindings ty) }
        | _ -> t)
  in
  let substitute t = substitute_choices ~parameters choices.choices (instantiate t) in
  let terms = List.map ~f:substitute in
  let header =
    Option.map clause.header ~f:(fun h ->
        let hd_ret = match h.S.hd_ret with [ S.Lunit _ ] -> [ S.Lwild ] | ret -> ret in
        {
          S.hd_name = { h.hd_name with pid_str = name };
          hd_ret;
          hd_args =
            List.map captured ~f:(fun x -> S.Lvar (S.mk_id ~loc:h.hd_name.pid_loc x))
            @ h.hd_args;
          hd_implicit =
            List.map h.hd_implicit ~f:(fun p ->
                {
                  p with
                  S.implicit_type =
                    Option.map p.S.implicit_type ~f:(substitute_type bindings);
                })
            @ List.map implicit ~f:(fun (x, pty) ->
                { S.implicit_name = x; implicit_type = Some pty; implicit_default = None });
        })
  in
  S.declare_implicit
    {
      clause with
      header;
      requires = terms clause.requires;
      ensures = terms clause.ensures;
      atomic_requires = terms clause.atomic_requires;
      atomic_ensures = terms clause.atomic_ensures;
      raises = List.map clause.raises ~f:(fun (p, t) -> (p, Option.map t ~f:substitute));
      given = [];
      callbacks = [];
    }
