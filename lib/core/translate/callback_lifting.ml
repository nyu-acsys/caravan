(** The contracts of lambdas passed for callback parameters: the callback clause with the
    caller's choices of the given predicates in place of their applications. *)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )
let ( let+ ) result f = Result.map result ~f
let lambda_prefix = "caravan$lambda$"

(** The path of the function lifted from [lambda], by which its call site finds it: its
    place, and its parameter, which tells the copies of a functor body apart. *)
let lambda_path (lambda : Typedtree.expression) =
  let at = lambda.exp_loc in
  let parameter =
    match lambda.exp_desc with
    | Texp_function (first :: _, _) -> Ident.unique_name first.fp_param
    | _ -> ""
  in
  Path.Pident
    (Ident.create_persistent
       (Printf.sprintf "%s%s$%d$%s" lambda_prefix at.loc_start.pos_fname
          at.loc_start.pos_cnum parameter))

let is_lambda_path path = String.is_prefix (Path.name path) ~prefix:lambda_prefix

(** [choice] with a name for each parameter: one that destructures, as [(acc, marker)],
    names its argument and matches it in the body. *)
let named_parameters (choice : S.callback_choice) =
  let params, body =
    List.fold_right
      (List.mapi choice.choice_params ~f:(fun i p -> (i, p)))
      ~init:([], choice.choice_body)
      ~f:(fun (i, (p : S.pat)) (params, body) ->
        match p.pat_desc with
        | Pid _ | Pwild -> (p :: params, body)
        | _ ->
            let x = S.mk_id ~loc:p.pat_loc (Printf.sprintf "choice$%d" i) in
            ( { S.pat_desc = Pid x; pat_loc = p.pat_loc } :: params,
              S.mk_term
                (Tmatch (S.mk_term (Tvar (Qid x)) p.pat_loc, [ (p, body) ]))
                body.term_loc ))
  in
  { choice with choice_params = params; choice_body = body }

(** The choices of the call at [at] as written, if a proof outline makes them. *)
let written_choices (annotations : Annotation.t list) ~(at : Location.t) =
  let at_call (a : Annotation.t) =
    Poly.equal (Annotation.kind a) Annotation.Choices
    && Option.exists a.outline ~f:(fun outline ->
        Option.exists outline.target ~f:(fun target -> Poly.equal target at))
  in
  match List.filter annotations ~f:at_call with
  | [] -> Ok None
  | [ a ] -> Result.map (Annotation.callback_choices a) ~f:Option.some
  | _ :: a :: _ -> Error (Report.error Type a.loc "A call has at most one set of choices")

(** The choices of the call at [at], if a proof outline makes them. *)
let choices (annotations : Annotation.t list) ~(at : Location.t) =
  Result.map
    (written_choices annotations ~at)
    ~f:
      (Option.map ~f:(fun (choices : S.callback_choices) ->
           { choices with choices = List.map choices.choices ~f:named_parameters }))

(** The prefix of the hidden given predicate of a callback clause that names fields of the
    function's parameters, which states that those parameters are the variables a call
    passes for them: [caravan_agreement_f cell]. *)
let agreement_prefix = "caravan_agreement_"

let is_agreement (g : S.given) =
  String.is_prefix g.given_name.pid_str ~prefix:agreement_prefix

(** The default choice of the agreement [g] at a call that passes the caller's variables
    [arguments] for the function's parameters, by their names: each parameter equals the
    variable passed for it. *)
let agreement_choice ~at ~arguments (g : S.given) =
  let term t = S.mk_term t at in
  let params =
    List.map g.given_params ~f:(fun (x, _) -> (x.S.pid_str, x.pid_str ^ "_agreed"))
  in
  let equalities =
    List.filter_map params ~f:(fun (x, formal) ->
        Option.map (List.Assoc.find arguments x ~equal:String.equal) ~f:(fun variable ->
            term
              (S.mk_op_apply
                 (S.mk_id ~fixity:Infix ~loc:at "===")
                 [
                   term (Tvar (Qid (S.mk_id ~loc:at formal)));
                   term (Tvar (Qid (S.mk_id ~loc:at variable)));
                 ])))
  in
  {
    S.choice_name = g.given_name;
    choice_params =
      List.map params ~f:(fun (_, formal) ->
          { S.pat_desc = Pid (S.mk_id ~loc:at formal); pat_loc = at });
    choice_body =
      Option.value
        (List.reduce equalities ~f:(fun a b ->
             term (S.mk_op_apply (S.mk_id ~fixity:Infix ~loc:at "&&") [ a; b ])))
        ~default:(term Ttrue);
    choice_loc = at;
  }

(** The caller's variables that [args], a call's arguments, pass for the parameters named
    [names], in order. *)
let argument_variables ~(names : string option list) (args : Typedtree.expression list) =
  let count = Int.min (List.length names) (List.length args) in
  List.filter_map
    (List.zip_exn (List.take names count) (List.take args count))
    ~f:(fun (name, arg) ->
      match (name, arg.Typedtree.exp_desc) with
      | Some x, Texp_ident (Path.Pident id, _, _) -> Some (x, Ident.name id)
      | _ -> None)

(** The choices of the call at [at] for the given predicates [given], where those about an
    exception, with a parameter of type [exn], that the call leaves out are [false], as an
    omitted raises clause: the callbacks raise nothing, and so does the call through them.
    An omitted agreement is the equalities with the variables [arguments] passes. *)
let choices_with_defaults ?(arguments = []) (annotations : Annotation.t list) ~at
    ~(given : S.given list) =
  let* chosen = choices annotations ~at in
  let chosen =
    Option.value chosen
      ~default:
        {
          S.choices_carried = None;
          choices = [];
          choices_implicit = [];
          choices_closure = None;
        }
  in
  let about_exception (g : S.given) =
    List.exists g.given_params ~f:(fun (_, pty) ->
        match pty with PTtyapp (Qid { pid_str = "exn"; _ }, []) -> true | _ -> false)
  in
  let default (g : S.given) =
    {
      S.choice_name = g.given_name;
      choice_params =
        List.map g.given_params ~f:(fun _ -> { S.pat_desc = Pwild; pat_loc = at });
      choice_body = S.mk_term Tfalse at;
      choice_loc = at;
    }
  in
  let chosen_by_caller (g : S.given) =
    List.exists chosen.choices ~f:(fun c ->
        String.equal c.S.choice_name.pid_str g.given_name.pid_str)
  in
  let omitted =
    List.filter given ~f:(fun g -> about_exception g && not (chosen_by_caller g))
  in
  let agreements =
    List.filter given ~f:(fun g -> is_agreement g && not (chosen_by_caller g))
  in
  Ok
    {
      chosen with
      choices =
        chosen.choices @ List.map omitted ~f:default
        @ List.map agreements ~f:(agreement_choice ~at ~arguments);
    }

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
let rec pty_of_type ?(identity = false) ~at (typ : Types.type_expr) : S.pty =
  let pty_of_type = pty_of_type ~identity in
  match Types.get_desc typ with
  | Tvar _ | Tunivar _ ->
      let name =
        if identity then Polymorphic_functions.identity_name typ
        else Polymorphic_functions.variable_name typ
      in
      PTtyvar (S.mk_id ~loc:at name)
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

(** [contract] with [pty] applied to the types it declares and [qualid] replacing the
    names it gives values. *)
let rec map_contract_types ~pty ?(qualid = fun _ -> None) (contract : S.contract) =
  let term =
    S.map_term (fun (t : S.term) ->
        match t.term_desc with
        | Tquant (q, binders, triggers, body) ->
            {
              t with
              term_desc =
                Tquant
                  ( q,
                    List.map binders ~f:(fun (x, ty) -> (x, Option.map ty ~f:pty)),
                    triggers,
                    body );
            }
        | Tcast (inner, ty) -> { t with term_desc = Tcast (inner, pty ty) }
        | Tvar q -> (
            match qualid q with Some q -> { t with term_desc = Tvar q } | None -> t)
        | _ -> t)
  in
  let terms = List.map ~f:term in
  {
    contract with
    header =
      Option.map contract.header ~f:(fun h ->
          {
            h with
            S.hd_args =
              List.map h.S.hd_args ~f:(function
                | S.Lghost (x, ty) -> S.Lghost (x, pty ty)
                | arg -> arg);
            hd_implicit =
              List.map h.hd_implicit ~f:(fun p ->
                  { p with S.implicit_type = Option.map p.S.implicit_type ~f:pty });
          });
    requires = terms contract.requires;
    ensures = terms contract.ensures;
    atomic_requires = terms contract.atomic_requires;
    atomic_ensures = terms contract.atomic_ensures;
    raises = List.map contract.raises ~f:(fun (p, t) -> (p, Option.map t ~f:term));
    atomic_raises = List.map contract.atomic_raises ~f:(fun (p, t) -> (p, term t));
    given =
      List.map contract.given ~f:(fun g ->
          {
            g with
            S.given_params = List.map g.S.given_params ~f:(fun (x, ty) -> (x, pty ty));
          });
    callbacks =
      List.map contract.callbacks ~f:(fun c ->
          {
            c with
            S.callback_contract = map_contract_types ~pty ~qualid c.S.callback_contract;
          });
  }

(** The names of the type variables that [contract]'s annotations use, without duplicates.
*)
let type_variable_names (contract : S.contract) =
  let names = ref [] in
  let rec collect (t : S.pty) =
    match t with
    | PTtyvar id -> names := id.S.pid_str :: !names
    | PTtyapp (_, arguments) | PTtuple arguments -> List.iter arguments ~f:collect
    | PTarrow (a, b) ->
        collect a;
        collect b
    | PTtyany | PTvariant _ -> ()
  in
  let (_ : S.contract) =
    map_contract_types contract ~pty:(fun t ->
        collect t;
        t)
  in
  List.dedup_and_sort !names ~compare:String.compare

(** [contract], of a member of a functor application whose parameters [bindings] give, at
    the application: a type whose path starts at a parameter, by name as in
    [Translate_context.instance_type], starts at its argument. *)
let instance_contract bindings (contract : S.contract) =
  let argument (q : S.qualid) =
    let rec head : S.qualid -> string = function
      | Qid x -> x.pid_str
      | Qdot (q, _) -> head q
    in
    List.find_map bindings ~f:(fun (parameter, argument) ->
        Option.some_if (String.equal (Ident.name parameter) (head q)) argument)
  in
  let rec rebase at (path : Path.t) : S.qualid -> S.qualid = function
    | Qid _ -> (
        match String.split (Path.name path) ~on:'.' with
        | [] -> S.Qid (S.mk_id ~loc:at (Path.name path))
        | first :: rest ->
            List.fold rest
              ~init:(S.Qid (S.mk_id ~loc:at first))
              ~f:(fun q name -> S.Qdot (q, S.mk_id ~loc:at name)))
    | Qdot (q, x) -> Qdot (rebase at path q, x)
  in
  let rec pty : S.pty -> S.pty = function
    | PTtyapp (q, arguments) ->
        let q =
          Option.value_map (argument q) ~default:q ~f:(fun a ->
              rebase (S.qualid_loc q) a q)
        in
        PTtyapp (q, List.map arguments ~f:pty)
    | PTtuple components -> PTtuple (List.map components ~f:pty)
    | PTarrow (a, b) -> PTarrow (pty a, pty b)
    | (PTtyany | PTtyvar _ | PTvariant _) as t -> t
  in
  map_contract_types ~pty
    ~qualid:(fun q -> Option.map (argument q) ~f:(fun a -> rebase (S.qualid_loc q) a q))
    contract

(** [worker], of a member of a functor application whose parameters [bindings] give, with
    its contracts at the application, as [instance_contract]. *)
let instance_worker bindings (worker : Polymorphic_functions.t) =
  if List.is_empty bindings then worker
  else
    {
      worker with
      given_predicates =
        (instance_contract bindings
           { S.empty_contract with given = worker.given_predicates })
          .given;
      callbacks =
        List.map worker.callbacks ~f:(fun c ->
            {
              c with
              callback_type = Translate_context.instance_type bindings c.callback_type;
              callback_contract = instance_contract bindings c.callback_contract;
            });
    }

(** The argument types of the function type [typ]. *)
let rec arrow_arguments (typ : Types.type_expr) =
  match Types.get_desc typ with
  | Tarrow (_, argument, result, _) -> argument :: arrow_arguments result
  | Tpoly (typ, []) -> arrow_arguments typ
  | _ -> []

(** The types of the function parameters [params]. *)
let parameter_types (params : Typedtree.function_param list) =
  List.map params ~f:(fun p ->
      match p.Typedtree.fp_kind with
      | Tparam_pat pattern | Tparam_optional_default (pattern, _) -> pattern.pat_type)

(** [contract], whose parameters have the types [argument_types] in order, with an
    agreement for each callback clause that names fields of the function's parameters: a
    hidden given predicate of those parameters that the function requires and passes to
    the callback with each call. A client's default choice equates them with the variables
    it passes, which its lambda may capture. *)
let with_agreements ~(argument_types : Types.type_expr list) (contract : S.contract) =
  let header = Option.value_map contract.header ~default:[] ~f:(fun h -> h.S.hd_args) in
  let typed =
    let count = Int.min (List.length header) (List.length argument_types) in
    List.filter_map
      (List.zip_exn (List.take header count) (List.take argument_types count))
      ~f:(function S.Lvar id, typ -> Some (id, typ) | _ -> None)
  in
  let callbacks = List.map (S.callback_parameters contract) ~f:(fun p -> p.S.pid_str) in
  let owners (clause : S.contract) =
    let bound =
      Option.value_map clause.header ~default:[] ~f:(fun h ->
          List.filter_map h.S.hd_args ~f:(function
            | S.Lvar id | Lghost (id, _) -> Some id.pid_str
            | _ -> None))
    in
    let found = ref [] in
    let outer (x : S.id) =
      (not (List.mem bound x.pid_str ~equal:String.equal))
      && not (List.mem callbacks x.pid_str ~equal:String.equal)
    in
    let rec spine (t : S.term) arguments =
      match t.term_desc with
      | Tapply (f, a) -> spine f (a :: arguments)
      | _ -> (t, arguments)
    in
    let rec bare (t : S.term) =
      match t.term_desc with Tcast (t, _) | Tattr (_, t) -> bare t | _ -> t
    in
    let visit (t : S.term) =
      (match t.term_desc with
      | Tfield ({ term_desc = Tvar (Qid x); _ }, _) when outer x ->
          found := x.pid_str :: !found
      | Tapply _ ->
          (* An atomic location, owned as a whole. *)
          begin match spine t [] with
          | { term_desc = Tvar (Qid { pid_str = "own"; _ }); _ }, location :: _ ->
              begin match (bare location).term_desc with
              | Tvar (Qid x) when outer x -> found := x.pid_str :: !found
              | _ -> ()
              end
          | _ -> ()
          end
      | _ -> ());
      t
    in
    List.iter
      (clause.requires @ clause.ensures @ clause.atomic_requires @ clause.atomic_ensures
      @ List.filter_map clause.raises ~f:snd)
      ~f:(fun t -> ignore (S.map_term visit t));
    List.filter typed ~f:(fun ((id : S.id), _) ->
        List.mem !found id.pid_str ~equal:String.equal)
  in
  let agreements =
    List.filter_map contract.callbacks ~f:(fun (callback : S.callback) ->
        match (callback.callback_contract.header, owners callback.callback_contract) with
        | Some h, (_ :: _ as owned) ->
            let at = callback.callback_loc in
            let name = agreement_prefix ^ h.hd_name.pid_str in
            if
              List.exists contract.given ~f:(fun g ->
                  String.equal g.S.given_name.pid_str name)
            then None
            else
              let given =
                {
                  S.given_name = S.mk_id ~loc:at name;
                  given_params =
                    List.map owned ~f:(fun ((id : S.id), typ) ->
                        (S.mk_id ~loc:at id.pid_str, pty_of_type ~at typ));
                  given_loc = at;
                }
              in
              let application =
                List.fold owned ~init:(S.mk_term (Tvar (Qid given.given_name)) at)
                  ~f:(fun f ((id : S.id), _) ->
                    S.mk_term (Tapply (f, S.mk_term (Tvar (Qid id)) at)) at)
              in
              Some (h.hd_name.pid_str, given, application)
        | _ -> None)
  in
  if List.is_empty agreements then contract
  else
    let given = contract.given @ List.map agreements ~f:(fun (_, g, _) -> g) in
    let pass =
      S.map_term
        (S.environments_passed
           ~given:(List.map agreements ~f:(fun (_, g, _) -> g.S.given_name.pid_str))
           ~parameters:(S.callback_parameters contract))
    in
    let applications = List.map agreements ~f:(fun (_, _, a) -> pass a) in
    {
      contract with
      given;
      requires = applications @ contract.requires;
      callbacks =
        List.map contract.callbacks ~f:(fun callback ->
            let clause = callback.callback_contract in
            match
              List.find agreements ~f:(fun (name, _, _) ->
                  Option.exists clause.header ~f:(fun h ->
                      String.equal h.S.hd_name.pid_str name))
            with
            | None -> callback
            | Some (_, _, application) ->
                let application = pass application in
                {
                  callback with
                  callback_contract =
                    {
                      clause with
                      requires = application :: clause.requires;
                      ensures = application :: clause.ensures;
                    };
                });
    }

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

(** The types that the choices [written] at a call give the type variables of the given
    predicates [given], by the types that annotate their parameters. *)
let choice_type_bindings (given : S.given list) (written : S.callback_choice list) =
  let rec bind bindings (declared : S.pty) (actual : S.pty) =
    match (declared, actual) with
    | PTtyvar id, _ ->
        if List.Assoc.mem bindings id.S.pid_str ~equal:String.equal then bindings
        else (id.pid_str, actual) :: bindings
    | PTtyapp (_, xs), PTtyapp (_, ys) | PTtuple xs, PTtuple ys -> (
        match List.zip xs ys with
        | Ok pairs -> List.fold pairs ~init:bindings ~f:(fun b (x, y) -> bind b x y)
        | Unequal_lengths -> bindings)
    | PTarrow (a, b), PTarrow (a', b') -> bind (bind bindings a a') b b'
    | _ -> bindings
  in
  List.fold given ~init:[] ~f:(fun bindings (g : S.given) ->
      match
        List.find written ~f:(fun c ->
            String.equal c.S.choice_name.pid_str g.given_name.pid_str)
      with
      | None -> bindings
      | Some choice ->
          let count =
            Int.min (List.length g.given_params) (List.length choice.choice_params)
          in
          List.fold
            (List.zip_exn
               (List.take g.given_params count)
               (List.take choice.choice_params count))
            ~init:bindings
            ~f:(fun bindings ((_, declared), (pattern : S.pat)) ->
              match pattern.pat_desc with
              | Pcast (_, actual) -> bind bindings declared actual
              | _ -> bindings))

(** [contract] with the type variables that [variables] name renamed to the names their
    types have, as [pty_of_type] gives them. *)
let canonical_contract_types ~variables (contract : S.contract) =
  if List.is_empty variables then contract
  else
    let bindings =
      List.map variables ~f:(fun (name, typ) -> (name, pty_of_type ~at:Location.none typ))
    in
    map_contract_types ~pty:(substitute_type bindings) contract

(** The attribute of an implicit parameter that stands for a runtime parameter of the
    function whose callback clause names it, and is a value of its type. *)
let value_attribute = "value"

(** The implicit parameters of [contract] that stand for runtime values. *)
let value_implicits (contract : S.contract option) =
  Option.value_map
    (Option.bind contract ~f:(fun c -> c.header))
    ~default:[]
    ~f:(fun h ->
      List.filter_map h.S.hd_implicit ~f:(fun p ->
          Option.some_if
            (List.mem p.S.implicit_name.pid_attrs value_attribute ~equal:String.equal)
            p.implicit_name.pid_str))

(** The attribute of an implicit parameter whose value the caller passes, fixed for the
    call. *)
let passed_attribute = "passed"

(** The implicit parameters of [contract] that its callers pass: in an atomic contract
    they are explicit ghost parameters, which its atomic update does not bind. *)
let passed_implicits (contract : S.contract option) =
  match contract with
  | Some c when S.is_atomic c ->
      S.carried_name
      :: Option.value_map c.header ~default:[] ~f:(fun h ->
          List.filter_map h.S.hd_implicit ~f:(fun p ->
              Option.some_if
                (List.mem p.S.implicit_name.pid_attrs passed_attribute ~equal:String.equal)
                p.implicit_name.pid_str))
  | _ -> []

(** The attribute of an implicit parameter of a callback clause that stands for a value
    fixed while the function runs: each closure relates it to its environment, by a
    relation that the callback's procedure, and the function, require to hold. *)
let tied_attribute = "tied"

(** The implicit parameters of the callback [clause] that are tied to its closures, with
    their types. *)
let tied_implicits (clause : S.contract) =
  Option.value_map clause.header ~default:[] ~f:(fun h ->
      List.filter_map h.S.hd_implicit ~f:(fun p ->
          Option.some_if
            (List.mem p.S.implicit_name.pid_attrs tied_attribute ~equal:String.equal)
            (p.implicit_name.pid_str, p.implicit_type)))

(** [p], marked as passed by the caller. *)
let passed (p : S.implicit_param) =
  {
    p with
    implicit_name =
      { p.implicit_name with pid_attrs = passed_attribute :: p.implicit_name.pid_attrs };
  }

(** The parameters of [params] that are variables, with their types and locations. *)
let named_parameters (params : Typedtree.function_param list) =
  List.filter_map params ~f:(fun p ->
      match p.Typedtree.fp_kind with
      | Tparam_pat { pat_desc = Tpat_var (x, _, _); pat_type; pat_loc; _ } ->
          Some (Ident.name x, pat_type, pat_loc)
      | _ -> None)

(** The terms of [clause]'s specifications, also in its nested clauses. *)
let rec clause_terms (clause : S.contract) =
  clause.requires @ clause.ensures @ clause.atomic_requires @ clause.atomic_ensures
  @ List.filter_map clause.raises ~f:snd
  @ List.concat_map clause.callbacks ~f:(fun nested ->
      clause_terms nested.S.callback_contract)

(** Whether [clause]'s specifications, also in its nested clauses, mention [x]. *)
let clause_mentions clause x = List.exists (clause_terms clause) ~f:(S.mentions x)

(** The names of a function's parameters [parameters] and the implicit parameters that its
    [contract] declares that the callback [clause] uses, also in its nested clauses, and
    the clause with them as its first implicit parameters, which the function passes: they
    denote its values at the callback's call. An implicit parameter of the function
    without a default, unlike one that accumulates progress, is fixed while the function
    runs, and so is tied to the callback's closures, as is one passed on from its own
    caller. *)
let outer_names ~(contract : S.contract option)
    ~(parameters : (string * Types.type_expr * Location.t) list) (clause : S.contract) =
  let header = Option.bind contract ~f:(fun c -> c.S.header) in
  let callbacks =
    Option.value_map contract ~default:[] ~f:(fun c ->
        List.map (S.callback_parameters c) ~f:(fun p -> p.S.pid_str))
  in
  let bound_by_clause =
    Option.value_map clause.header ~default:[] ~f:(fun h ->
        List.filter_map h.S.hd_args ~f:(function
          | S.Lvar id | Lghost (id, _) -> Some id.pid_str
          | _ -> None)
        @ List.map h.S.hd_implicit ~f:(fun p -> p.S.implicit_name.pid_str))
  in
  let parameters =
    List.map parameters ~f:(fun (x, typ, at) -> (x, `Parameter (typ, at)))
  in
  let implicit =
    Option.value_map header ~default:[] ~f:(fun h ->
        List.map h.S.hd_implicit ~f:(fun p -> (p.S.implicit_name.pid_str, `Implicit p)))
  in
  let terms = clause_terms clause in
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
                   S.implicit_name =
                     S.mk_id ~attrs:[ value_attribute; passed_attribute ] ~loc:at x;
                   implicit_type = Some (pty_of_type ~at typ);
                   implicit_default = None;
                 }
           | `Implicit (p : S.implicit_param) -> (
               let p =
                 if
                   List.mem p.implicit_name.pid_attrs passed_attribute ~equal:String.equal
                   || Option.is_none p.implicit_default
                      && not (String.equal x S.carried_name)
                 then
                   {
                     p with
                     implicit_name =
                       {
                         p.implicit_name with
                         pid_attrs = tied_attribute :: p.implicit_name.pid_attrs;
                       };
                   }
                 else p
               in
               match p.implicit_type with
               | Some _ -> Ok (passed { p with implicit_default = None })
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

(** The range of [lambda], an argument of the call at [call] among [arguments], with the
    annotations that follow it before the call continues: a [(*@ proof e *)] after it is
    ghost code at its return, as after a function. *)
let lambda_extent ~(call : Location.t) (arguments : Typedtree.expression list)
    (lambda : Typedtree.expression) =
  let following =
    List.filter_map arguments ~f:(fun argument ->
        Option.some_if
          (argument.exp_loc.loc_start.pos_cnum >= lambda.exp_loc.loc_end.pos_cnum)
          argument.exp_loc.loc_start)
    |> List.min_elt ~compare:(fun (a : Lexing.position) b ->
        Int.compare a.pos_cnum b.pos_cnum)
  in
  { lambda.exp_loc with loc_end = Option.value following ~default:call.loc_end }

(** The names that the proof annotations of the lambda at [at], its extent, use: outline
    steps whose targets lie in it, and inline annotations written in it. *)
let lambda_proof_names (annotations : Annotation.t list) ~(at : Location.t) =
  let inside (loc : Location.t) =
    String.equal loc.loc_start.pos_fname at.loc_start.pos_fname
    && loc.loc_start.pos_cnum >= at.loc_start.pos_cnum
    && loc.loc_end.pos_cnum <= at.loc_end.pos_cnum
  in
  let placed (a : Annotation.t) =
    match a.outline with
    | Some { target = Some target; _ } -> inside target
    | Some { target = None; _ } -> false
    | None -> inside a.loc
  in
  let names = Translate_context.term_names in
  let without bound =
    List.filter ~f:(fun x -> not (List.mem bound x ~equal:String.equal))
  in
  let annotation_names (a : Annotation.t) =
    let lets =
      Option.value_map a.outline ~default:[] ~f:(fun o ->
          List.concat_map o.lets ~f:(fun (_, rhs) -> Proof_terms.proof_names rhs))
    in
    let+ own =
      match Annotation.kind a with
      | Scope ->
          let+ scope = Annotation.scope a in
          without
            (scope.scope_operation.pid_str
            :: Option.value_map scope.scope_state ~default:[] ~f:S.pat_names)
            (Proof_terms.proof_names scope.scope_body)
      | Ghost ->
          let+ statements = Annotation.ghost_stmts a in
          List.concat_map statements ~f:(function
            | S.Fold t | Unfold t | Assert t | Cut t | Ghost_call t -> names t
            | Fold_with (t, witnesses) | Unfold_with (t, witnesses) ->
                names t @ List.concat_map witnesses ~f:(fun (_, w) -> names w))
      | Loop ->
          let+ spec = Annotation.loop_spec a in
          List.concat_map (spec.invariants @ spec.loop_variant) ~f:names
          @ List.concat_map spec.state_invariants ~f:(fun (patterns, t) ->
              without (List.concat_map patterns ~f:S.pat_names) (names t))
          @ List.concat_map spec.loop_raises ~f:(fun (p, t) ->
              without (S.pat_names p) (Option.value_map t ~default:[] ~f:names))
          @ List.concat_map spec.invariant_witnesses ~f:(fun (_, t) -> names t)
      | Proof -> Result.map (Annotation.proof a) ~f:Proof_terms.proof_names
      | _ -> Ok []
    in
    lets @ own
  in
  let+ names =
    Result.all (List.map (List.filter annotations ~f:placed) ~f:annotation_names)
  in
  List.concat names |> List.dedup_and_sort ~compare:String.compare

(** What a callback whose clause is [clause] may raise, if it may: the exceptions its
    [raises] clauses name, with [resolve] the key of a constructor. *)
let raising_set ~resolve (clause : S.contract) =
  Option.some_if
    (not (List.is_empty clause.raises && List.is_empty clause.atomic_raises))
    (Exceptions.declared_raises ~resolve clause)

(** The terms of [clause]'s contract. *)
let clause_terms (clause : S.contract) =
  clause.requires @ clause.ensures @ clause.atomic_requires @ clause.atomic_ensures
  @ List.filter_map clause.raises ~f:snd

(** Whether the preconditions of [contract] name the carried value, through its given
    predicates, which makes it an implicit parameter of the contract's procedure. *)
let names_carried (contract : S.contract) =
  List.exists
    (contract.requires @ contract.atomic_requires)
    ~f:(S.mentions S.carried_name)

(** The names that the pattern of [with carried p] binds and that the choices satisfying
    [chosen] use, in the pattern's order, with the types it gives them. *)
let carried_bindings ~chosen (choices : S.callback_choices) =
  match choices.choices_carried with
  | None -> []
  | Some pattern ->
      let names = Translate_context.term_names in
      let used =
        List.concat_map choices.choices ~f:(fun choice ->
            if not (chosen choice) then []
            else
              let parameters = List.concat_map choice.S.choice_params ~f:S.pat_names in
              List.filter (names choice.choice_body) ~f:(fun x ->
                  not (List.mem parameters x ~equal:String.equal)))
      in
      let rec typed (p : S.pat) =
        match p.pat_desc with
        | Pid x -> [ (x, None) ]
        | Pcast ({ pat_desc = Pid x; _ }, pty) -> [ (x, Some pty) ]
        | Pcast (p, _) | Pconstr (_, Some p) -> typed p
        | Ptuple ps -> List.concat_map ps ~f:typed
        | Pwild | Pconstr (_, None) | Pconst _ -> []
      in
      List.filter (typed pattern) ~f:(fun ((x : S.id), _) ->
          List.mem used x.pid_str ~equal:String.equal)

(** The names free in the bodies of the choices, other than the carried names. *)
let choice_names (choices : S.callback_choices) =
  let carried = Option.value_map choices.choices_carried ~default:[] ~f:S.pat_names in
  List.concat_map choices.choices ~f:(fun choice ->
      let parameters = carried @ List.concat_map choice.S.choice_params ~f:S.pat_names in
      List.filter (Translate_context.term_names choice.choice_body) ~f:(fun x ->
          not (List.mem parameters x ~equal:String.equal)))

(** The names that a lambda lifted for one of the callback [clauses] has without capturing
    them: the carried names, the clauses' parameters and the names their contracts use. *)
let clause_bound (choices : S.callback_choices) (clauses : S.contract list) =
  Option.value_map choices.choices_carried ~default:[] ~f:S.pat_names
  @ List.concat_map clauses ~f:(fun clause ->
      Option.value_map clause.header ~default:[] ~f:(fun h ->
          h.S.hd_name.pid_str
          :: List.filter_map h.hd_args ~f:(function
            | S.Lvar id | Lghost (id, _) -> Some id.pid_str
            | _ -> None)
          @ List.map h.hd_implicit ~f:(fun p -> p.S.implicit_name.pid_str))
      @ List.concat_map (clause_terms clause) ~f:Translate_context.term_names)

(** The carried names that some choice uses: the components of the closure's carried
    value. *)
let carried_names choices = carried_bindings ~chosen:(fun _ -> true) choices

(** The carried names that the choices of the predicates [clause] names use: the leading
    implicit parameters of the lambda lifted for it. *)
let carried_parameters choices (clause : S.contract) =
  let mentioned = List.concat_map (clause_terms clause) ~f:Translate_context.term_names in
  carried_bindings choices ~chosen:(fun choice ->
      List.mem mentioned choice.S.choice_name.pid_str ~equal:String.equal)

(** [nested], a nested clause of [clause], headed by the parameter of [own] at the
    position of its head among [clause]'s arguments. *)
let headed_by ~(clause : S.contract) ~own (nested : S.callback) =
  let arguments = Option.value_map clause.header ~default:[] ~f:(fun h -> h.S.hd_args) in
  let rename (h : S.header) =
    match
      List.findi arguments ~f:(fun _ argument ->
          match argument with
          | S.Lvar x -> String.equal x.pid_str h.hd_name.pid_str
          | _ -> false)
    with
    | Some (i, _) ->
        begin match List.nth own i with
        | Some (Some x) -> { h with hd_name = { h.hd_name with pid_str = x } }
        | Some None | None -> h
        end
    | None -> h
  in
  {
    nested with
    callback_contract =
      {
        nested.callback_contract with
        header = Option.map nested.callback_contract.header ~f:rename;
      };
  }

(** The contract of the lambda lifted to [name] for the callback clause [clause], its
    captured variables [captured] first. The nested clauses of [clause] are headed by the
    lambda's own parameters [own], in order, by their names if they are variables. *)
let lifted_contract ~name ~captured ?(outer_implicit = []) ~own ~parameters ~given
    ~bindings ~(choices : S.callback_choices) (clause : S.contract) =
  let outer_names =
    List.map outer_implicit ~f:(fun (p : S.implicit_param) -> p.implicit_name.pid_str)
  in
  (* The function's parameters that the clause names are renamed apart from the captured
     variables and the outer names, which may have their names. *)
  let clause =
    let implicit_names =
      Option.value_map clause.header ~default:[] ~f:(fun h ->
          List.map h.S.hd_implicit ~f:(fun p -> p.S.implicit_name.pid_str))
    in
    let clashing =
      List.filter (value_implicits (Some clause)) ~f:(fun x ->
          List.mem captured x ~equal:String.equal)
      @ List.filter implicit_names ~f:(fun x ->
          List.mem outer_names x ~equal:String.equal)
      |> List.dedup_and_sort ~compare:String.compare
    in
    if List.is_empty clashing then clause
    else
      let renamed x = x ^ "_outer" in
      let rename =
        S.map_term (fun (t : S.term) ->
            match t.term_desc with
            | Tvar (Qid x) when List.mem clashing x.pid_str ~equal:String.equal ->
                { t with term_desc = Tvar (Qid { x with pid_str = renamed x.pid_str }) }
            | _ -> t)
      in
      let terms = List.map ~f:rename in
      {
        clause with
        header =
          Option.map clause.header ~f:(fun h ->
              {
                h with
                S.hd_implicit =
                  List.map h.S.hd_implicit ~f:(fun p ->
                      if List.mem clashing p.S.implicit_name.pid_str ~equal:String.equal
                      then
                        {
                          p with
                          S.implicit_name =
                            {
                              p.implicit_name with
                              pid_str = renamed p.implicit_name.pid_str;
                            };
                        }
                      else p);
              });
        requires = terms clause.requires;
        ensures = terms clause.ensures;
        atomic_requires = terms clause.atomic_requires;
        atomic_ensures = terms clause.atomic_ensures;
        raises = List.map clause.raises ~f:(fun (p, t) -> (p, Option.map t ~f:rename));
      }
  in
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
          (* The outer names and the carried names come first: the closure passes them
             before the interface's implicit arguments. *)
          hd_implicit =
            List.map outer_implicit ~f:passed
            @ List.map (carried_parameters choices clause) ~f:(fun (x, pty) ->
                {
                  S.implicit_name =
                    { x with pid_attrs = passed_attribute :: x.S.pid_attrs };
                  implicit_type = Option.map pty ~f:(substitute_type bindings);
                  implicit_default = None;
                })
            @ List.map h.hd_implicit ~f:(fun p ->
                {
                  p with
                  S.implicit_type =
                    Option.map p.S.implicit_type ~f:(substitute_type bindings);
                })
            @ List.map implicit ~f:(fun (x, pty) ->
                { S.implicit_name = x; implicit_type = Some pty; implicit_default = None });
          hd_arg_types = h.hd_arg_types;
          hd_ret_type = h.hd_ret_type;
        })
  in
  S.declare_implicit
    {
      clause with
      header;
      (* A clause with atomic specifications makes the lambda an atomic function. *)
      atomic = clause.atomic || S.is_atomic clause;
      requires = terms clause.requires;
      ensures = terms clause.ensures;
      atomic_requires = terms clause.atomic_requires;
      atomic_ensures = terms clause.atomic_ensures;
      raises = List.map clause.raises ~f:(fun (p, t) -> (p, Option.map t ~f:substitute));
      given = [];
      callbacks = List.map clause.callbacks ~f:(headed_by ~clause ~own);
    }
