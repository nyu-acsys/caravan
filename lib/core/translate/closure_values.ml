(** Closure values: partial applications of the program's functions, and lambdas, used as
    values, in data or as results, rather than passed for callbacks. Each function type of
    such values is represented by a variant with a constructor per producer, whose
    arguments are the values the partial application supplies or the lambda captures. *)

open Base

let ( let* ) = Result.( >>= )

type producer = {
  expression : Typedtree.expression;
  callee : Ident.t;
      (** The function the closures apply; for a lambda, a name for its constructor. *)
  supplied : Typedtree.expression list;
      (** The values the closure captures: a partial application's arguments, or the
          variables a lambda uses from its context. *)
  lambda : Ident.t list option;
      (** For a lambda, the variables it captures, which its body uses by these names. *)
}

type closure_type = {
  declaration : Typedtree.type_declaration;
  function_type : Types.type_expr;  (** The function type the variant represents. *)
}

type import = {
  imported : Typedtree.type_declaration;
  original : Path.t;  (** The external type this declaration stands for. *)
  abbreviation : bool;  (** A function type's abbreviation, rather than a variant. *)
}

type t = {
  types : closure_type list;
  constructors : (Typedtree.expression * Data_types.constructor_description) list;
      (** Each producer, with the constructor that represents it. *)
  imports : import list;
      (** The types of other compilation units that the closure types' function types use:
          variants, and abbreviations of function types. *)
  callees : (Data_types.constructor_description * producer) list;
      (** Each constructor, with a producer of its closure values. *)
  externals : Data_types.constructor_description list;
      (** Each variant's constructor for closures that other compilation units produce. *)
}

let empty = { types = []; constructors = []; imports = []; callees = []; externals = [] }

(** The partial application [e] of a function with arity [arity]: its function and the
    supplied arguments. *)
let partial ~arity (e : Typedtree.expression) =
  match e.exp_desc with
  | Texp_apply ({ exp_desc = Texp_ident (Pident id, _, _); _ }, args) ->
      let supplied =
        List.map args ~f:(function
          | Asttypes.Nolabel, Typedtree.Arg a -> Some a
          | _ -> None)
        |> Option.all
      in
      Option.bind supplied ~f:(fun supplied ->
          Option.bind (arity id) ~f:(fun n ->
              Option.some_if (List.length supplied < n) (id, supplied)))
  | _ -> None

(** The variables of the enclosing scope that the lambda [e] uses, each with a use: all
    but those it binds and the structure's own, [top]. *)
let captured ~top (e : Typedtree.expression) =
  let bound = ref [] and used = ref [] in
  let pat (type k) iterator (p : k Typedtree.general_pattern) =
    List.iter (Typedtree.pat_bound_idents p) ~f:(fun id -> bound := id :: !bound);
    Tast_iterator.default_iterator.pat iterator p
  in
  let expr iterator (e : Typedtree.expression) =
    begin match e.exp_desc with
    | Texp_ident (Pident id, _, _) -> used := (id, e) :: !used
    | Texp_function (params, _) ->
        List.iter params ~f:(fun (p : Typedtree.function_param) ->
            bound := p.fp_param :: !bound)
    | Texp_for (id, _, _, _, _, _) -> bound := id :: !bound
    | _ -> ()
    end;
    Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with pat; expr } in
  iterator.expr iterator e;
  List.rev !used
  |> List.filter ~f:(fun (id, _) ->
      not (List.mem !bound id ~equal:Ident.same || List.mem top id ~equal:Ident.same))
  |> List.stable_dedup ~compare:(fun (a, _) (b, _) -> Ident.compare a b)

(** The closure values that [structure] produces: partial applications and lambdas used as
    values, in data or as results, rather than passed directly to a call, which are
    callbacks, or defining a function. *)
let producers ~arity (structure : Typedtree.structure) =
  let top =
    List.concat_map structure.str_items ~f:(fun item ->
        match item.str_desc with
        | Tstr_value (_, bindings) ->
            List.concat_map bindings ~f:(fun (b : Typedtree.value_binding) ->
                Typedtree.pat_bound_idents b.vb_pat)
        | _ -> [])
  in
  let found = ref [] in
  let rec visit (iterator : Tast_iterator.iterator) (e : Typedtree.expression) =
    match (partial ~arity e, e.exp_desc) with
    | Some (callee, supplied), _ ->
        found := { expression = e; callee; supplied; lambda = None } :: !found;
        List.iter supplied ~f:(iterator.expr iterator)
    | None, Texp_apply (callee, args) ->
        iterator.expr iterator callee;
        (* A parameter of a named type of closures takes closure values, not callbacks. *)
        let rec named (typ : Types.type_expr) = function
          | 0 -> (
              match Types.get_desc typ with
              | Tarrow (_, a, _, _) -> closure_type a
              | _ -> false)
          | i -> (
              match Types.get_desc typ with
              | Tarrow (_, _, rest, _) -> named rest (i - 1)
              | _ -> false)
        and closure_type a =
          match Types.get_desc a with
          | Tconstr _ -> not (Datatypes.wraps_function callee.exp_env a)
          | Tpoly (a, []) -> closure_type a
          | _ -> false
        in
        List.iteri args ~f:(fun i -> function
          | _, Typedtree.Arg a ->
              begin match (partial ~arity a, a.exp_desc) with
              | Some (producer, supplied), _ when named callee.exp_type i ->
                  found :=
                    { expression = a; callee = producer; supplied; lambda = None }
                    :: !found;
                  List.iter supplied ~f:(iterator.expr iterator)
              | Some (_, supplied), _ -> List.iter supplied ~f:(iterator.expr iterator)
              | None, Texp_function _ when not (named callee.exp_type i) ->
                  defining iterator a
              | None, _ -> iterator.expr iterator a
              end
          | _, Typedtree.Omitted _ -> ())
    | None, Texp_function _ ->
        let uses = captured ~top e in
        let at = e.exp_loc.loc_start in
        let callee =
          Ident.create_local
            (Printf.sprintf "lambda_%d_%d" at.pos_lnum (at.pos_cnum - at.pos_bol))
        in
        found :=
          {
            expression = e;
            callee;
            supplied = List.map uses ~f:snd;
            lambda = Some (List.map uses ~f:fst);
          }
          :: !found;
        defining iterator e
    | None, _ -> Tast_iterator.default_iterator.expr iterator e
  (* The function [e] that a binding defines, or a call takes: its body, after the
     functions it is through type constraints, holds the producers. *)
  and defining iterator (e : Typedtree.expression) =
    match e.exp_desc with
    | Texp_function (params, body) ->
        List.iter params ~f:(fun (p : Typedtree.function_param) ->
            match p.fp_kind with
            | Tparam_optional_default (_, default) -> iterator.expr iterator default
            | Tparam_pat _ -> ());
        begin match body with
        | Tfunction_body ({ exp_desc = Texp_function _; _ } as staged) ->
            defining iterator staged
        | Tfunction_body body -> iterator.expr iterator body
        | Tfunction_cases { cases; _ } -> List.iter cases ~f:(iterator.case iterator)
        end
    | _ -> iterator.expr iterator e
  in
  let value_binding iterator (binding : Typedtree.value_binding) =
    match binding.vb_expr.exp_desc with
    | Texp_function _ -> defining iterator binding.vb_expr
    | _ -> Tast_iterator.default_iterator.value_binding iterator binding
  in
  let iterator = { Tast_iterator.default_iterator with expr = visit; value_binding } in
  iterator.structure iterator structure;
  List.rev !found

(** The source type of [typ], with its type variables named by [names]. *)
let rec source_type names (typ : Types.type_expr) =
  match Types.get_desc typ with
  | Tvar _ | Tunivar _ ->
      Ast_helper.Typ.var
        (Option.value
           (List.Assoc.find names (Types.get_id typ) ~equal:Int.equal)
           ~default:"_")
  | Tarrow (label, a, b, _) ->
      Ast_helper.Typ.arrow label (source_type names a) (source_type names b)
  | Ttuple components ->
      Ast_helper.Typ.tuple
        (List.map components ~f:(fun (label, t) -> (label, source_type names t)))
  | Tconstr (path, arguments, _) ->
      Ast_helper.Typ.constr
        (Location.mknoloc (Untypeast.lident_of_path path))
        (List.map arguments ~f:(source_type names))
  | Tpoly (t, []) -> source_type names t
  | _ -> Ast_helper.Typ.any ()

let variables typ = List.map (Ctype.free_variables typ) ~f:Types.get_id

(** The variants and function type abbreviations of other compilation units that the
    function types [types] use, with their declarations in [env]. *)
let external_types env types =
  let rec visit found typ =
    match Types.get_desc typ with
    | Tconstr (path, arguments, _) ->
        let found = List.fold arguments ~init:found ~f:visit in
        if
          (not (Ident.global (Path.head path)))
          || List.exists found ~f:(fun (seen, _) -> Path.same seen path)
        then found
        else
          begin match Env.find_type path env with
          | declaration ->
              begin match (declaration.type_kind, declaration.type_manifest) with
              | Type_variant (constructors, _), _ ->
                  List.fold constructors ~init:((path, declaration) :: found)
                    ~f:(fun found c ->
                      match c.cd_args with
                      | Cstr_tuple arguments -> List.fold arguments ~init:found ~f:visit
                      | Cstr_record _ -> found)
              | Type_abstract _, Some body
                when match Types.get_desc body with Tarrow _ -> true | _ -> false ->
                  visit ((path, declaration) :: found) body
              | _ -> found
              end
          | exception Stdlib.Not_found -> found
          end
    | Tarrow (_, a, b, _) -> visit (visit found a) b
    | Ttuple components ->
        List.fold components ~init:found ~f:(fun found (_, t) -> visit found t)
    | _ -> found
  in
  List.rev (List.fold types ~init:[] ~f:visit)

(** A declaration standing for the external type [path]: a re-export of a variant, or an
    abbreviation's body. *)
let import index (path, (declaration : Types.type_declaration)) =
  let parameters = List.map declaration.type_params ~f:Types.get_id in
  let names = List.mapi parameters ~f:(fun i v -> (v, "v" ^ Int.to_string i)) in
  let params =
    List.map names ~f:(fun (_, name) ->
        (Ast_helper.Typ.var name, (Asttypes.NoVariance, Asttypes.NoInjectivity)))
  in
  let name = Location.mknoloc (Printf.sprintf "caravan_import_%d" index) in
  match (declaration.type_kind, declaration.type_manifest) with
  | Type_variant (constructors, _), _ ->
      let case (c : Types.constructor_declaration) =
        Ast_helper.Type.constructor
          (Location.mknoloc (Ident.name c.cd_id))
          ~args:
            (Pcstr_tuple
               (match c.cd_args with
               | Cstr_tuple arguments -> List.map arguments ~f:(source_type names)
               | Cstr_record _ -> []))
      in
      Ast_helper.Type.mk ~params
        ~manifest:
          (Ast_helper.Typ.constr
             (Location.mknoloc (Untypeast.lident_of_path path))
             (List.map names ~f:(fun (_, name) -> Ast_helper.Typ.var name)))
        ~kind:(Ptype_variant (List.map constructors ~f:case))
        name
  | _, manifest ->
      Ast_helper.Type.mk ~params
        ?manifest:(Option.map manifest ~f:(source_type names))
        name

(** The function types that the parameterized types [declarations] store, in [env]. *)
let stored_function_types env (declarations : Types.type_declaration list) =
  List.concat_map declarations ~f:(fun declaration ->
      if List.is_empty declaration.type_params then []
      else
        let arguments =
          match declaration.type_kind with
          | Type_variant (constructors, _) ->
              List.concat_map constructors ~f:(fun c ->
                  match c.cd_args with
                  | Cstr_tuple arguments -> arguments
                  | Cstr_record labels -> List.map labels ~f:(fun l -> l.ld_type))
          | Type_record (labels, _) -> List.map labels ~f:(fun l -> l.ld_type)
          | _ -> []
        in
        List.filter_map arguments ~f:(fun t ->
            let t = Ctype.expand_head env t in
            match Types.get_desc t with Tarrow _ -> Some t | _ -> None))

(** An error at a producer of the function type [instance] if it is a strict instance of
    one of [general]: its closures would be stored, or represented, at type variables,
    which a producer at an instance cannot fill. *)
let check_instance env ~general (instance, (members : producer list)) =
  let strict g =
    Ctype.is_moregeneral env g instance
    && not (Ctype.is_equal env true [ g ] [ instance ])
  in
  match (List.exists general ~f:strict, members) with
  | true, p :: _ ->
      Report.unsupported p.expression.exp_loc
        "A closure value whose producer is less polymorphic than the type storing it"
  | _ -> Ok ()

(** The variables of [structure] that are not closure values: functions, and function
    parameters of function types, which may be callbacks. A parameter of a named type of
    closures is one. *)
let not_closures (structure : Typedtree.structure) =
  let found = ref [] in
  let value_binding iterator (binding : Typedtree.value_binding) =
    begin match (binding.vb_pat.pat_desc, binding.vb_expr.exp_desc) with
    | Tpat_var (id, _, _), Texp_function _ -> found := id :: !found
    | _ -> ()
    end;
    Tast_iterator.default_iterator.value_binding iterator binding
  in
  let expr iterator (e : Typedtree.expression) =
    begin match e.exp_desc with
    | Texp_function (params, _) ->
        List.iter params ~f:(fun (p : Typedtree.function_param) ->
            let named =
              match p.fp_kind with
              | Tparam_pat pattern | Tparam_optional_default (pattern, _) -> (
                  match Types.get_desc pattern.pat_type with
                  | Tconstr _ -> true
                  | _ -> false)
            in
            if not named then found := p.fp_param :: !found)
    | _ -> ()
    end;
    Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with value_binding; expr } in
  iterator.structure iterator structure;
  !found

(** The constructor of the variant [index] for the closures that other compilation units
    produce, which no closure specification of the program describes. *)
let external_constructor index =
  String.capitalize (Printf.sprintf "caravan_closure_%d" index) ^ "_external"

let is_external_constructor name =
  String.is_prefix name ~prefix:"Caravan_closure_"
  && String.is_suffix name ~suffix:"_external"

(** The closure type of the producer [p] and the types of the values it captures: for a
    partial application, those of an instance of its function's scheme, so that a producer
    at an instance stores its closures at the function's own type. *)
let general_types env (p : producer) =
  let occurrence () =
    (p.expression.exp_type, List.map p.supplied ~f:(fun a -> a.Typedtree.exp_type))
  in
  let rec split n typ =
    if n = 0 then Some ([], typ)
    else
      match Types.get_desc (Ctype.expand_head env typ) with
      | Tarrow (Nolabel, argument, result, _) ->
          Option.map
            (split (n - 1) result)
            ~f:(fun (arguments, result) -> (argument :: arguments, result))
      | _ -> None
  in
  match p.expression.exp_desc with
  | Texp_apply ({ exp_desc = Texp_ident (_, _, declaration); _ }, _) ->
      begin match
        split (List.length p.supplied) (Ctype.generic_instance declaration.val_type)
      with
      | Some (supplied, typ) -> (typ, supplied)
      | None -> occurrence ()
      end
  | _ -> occurrence ()

(** The variant declarations for [producers], one per function type up to renaming of its
    type variables, typed in [env]. *)
let declare ?(declarations = []) ?(called = []) env (producers : producer list) =
  let* () =
    Result.all_unit
      (List.map producers ~f:(fun p ->
           let function_typed (a : Typedtree.expression) =
             match Types.get_desc (Ctype.expand_head a.exp_env a.exp_type) with
             | Tarrow _ -> true
             | _ -> false
           in
           if Option.is_some p.lambda && List.exists p.supplied ~f:function_typed then
             Report.unsupported p.expression.exp_loc
               "A closure value from a lambda using a local function"
           else Ok ()))
  in
  let* () =
    Result.all_unit
      (List.map producers ~f:(fun p ->
           let typ, supplied = general_types env p in
           let own = variables typ in
           if
             List.for_all supplied ~f:(fun a ->
                 List.for_all (variables a) ~f:(fun v -> List.mem own v ~equal:Int.equal))
           then Ok ()
           else
             Report.unsupported p.expression.exp_loc
               "A closure value capturing values of types that its function type does \
                not determine"))
  in
  let groups =
    List.fold producers ~init:[] ~f:(fun groups p ->
        let general, _ = general_types env p in
        let same (typ, _) = Ctype.is_equal env true [ typ ] [ general ] in
        match List.find groups ~f:same with
        | Some _ ->
            List.map groups ~f:(fun ((typ, members) as group) ->
                if same group then (typ, p :: members) else (typ, members))
        | None -> (general, [ p ]) :: groups)
    |> List.rev_map ~f:(fun (typ, members) -> (typ, List.rev members))
  in
  (* A type whose closures the program only calls has no producers of its own. *)
  let groups =
    List.fold called ~init:groups ~f:(fun groups typ ->
        if
          List.exists groups ~f:(fun (known, _) ->
              Ctype.is_equal env true [ known ] [ typ ])
        then groups
        else groups @ [ (typ, []) ])
  in
  let constructor index (p : producer) =
    Printf.sprintf "Caravan_closure_%d_%s_%d" index (Ident.name p.callee)
      (List.length p.supplied)
  in
  let external_case index =
    Ast_helper.Type.constructor
      (Location.mknoloc (external_constructor index))
      ~args:
        (Pcstr_tuple
           [ Ast_helper.Typ.constr (Location.mknoloc (Longident.Lident "int")) [] ])
  in
  let declaration index (function_type, members) =
    let parameters = variables function_type in
    let names = List.mapi parameters ~f:(fun i v -> (v, "v" ^ Int.to_string i)) in
    let members =
      List.dedup_and_sort members ~compare:(fun a b ->
          String.compare (constructor index a) (constructor index b))
    in
    let case (p : producer) =
      let typ, supplied = general_types env p in
      (* The producer's variables, named as the family's that they stand for. *)
      let renaming =
        List.zip_exn (variables typ) parameters
        |> List.map ~f:(fun (own, family) ->
            (own, List.Assoc.find_exn names family ~equal:Int.equal))
      in
      Ast_helper.Type.constructor
        (Location.mknoloc (constructor index p))
        ~args:(Pcstr_tuple (List.map supplied ~f:(source_type renaming)))
    in
    Ast_helper.Type.mk
      ~params:
        (List.map names ~f:(fun (_, name) ->
             (Ast_helper.Typ.var name, (Asttypes.NoVariance, Asttypes.NoInjectivity))))
      ~kind:(Ptype_variant (List.map members ~f:case @ [ external_case index ]))
      (Location.mknoloc (Printf.sprintf "caravan_closure_%d" index))
  in
  let at =
    Option.value_map (List.hd producers) ~default:Location.none ~f:(fun p ->
        p.expression.exp_loc)
  in
  let externals = external_types env (List.map groups ~f:fst) in
  let general =
    List.map groups ~f:fst
    @ stored_function_types env (declarations @ List.map externals ~f:snd)
  in
  let* () = Result.all_unit (List.map groups ~f:(check_instance env ~general)) in
  let* typed, env =
    try
      let typed, _, _, _, env =
        Typemod.type_structure env
          (List.mapi groups ~f:(fun index group ->
               Ast_helper.Str.type_ Asttypes.Recursive [ declaration index group ])
          @ List.mapi externals ~f:(fun index outside ->
              Ast_helper.Str.type_ Asttypes.Nonrecursive [ import index outside ]))
      in
      Ok (typed, env)
    with exn ->
      Error
        (Option.value (Report.of_exn exn)
           ~default:(Report.error Unsupported at (Stdlib.Printexc.to_string exn)))
  in
  let declared =
    List.concat_map typed.str_items ~f:(fun item ->
        match item.str_desc with Tstr_type (_, declarations) -> declarations | _ -> [])
  in
  let declared_types, declared_imports = List.split_n declared (List.length groups) in
  let types =
    List.map2_exn declared_types groups ~f:(fun declaration (function_type, _) ->
        { declaration; function_type })
  in
  let imports =
    List.map2_exn declared_imports externals
      ~f:(fun imported (original, (declaration : Types.type_declaration)) ->
        {
          imported;
          original;
          abbreviation =
            (match declaration.type_kind with Type_variant _ -> false | _ -> true);
        })
  in
  let* constructors =
    Result.all
      (List.concat
         (List.mapi groups ~f:(fun index (_, members) ->
              List.map members ~f:(fun p ->
                  match
                    Env.find_constructor_by_name
                      (Longident.Lident (constructor index p))
                      env
                  with
                  | description -> Ok (p, description)
                  | exception Stdlib.Not_found ->
                      Report.internal p.expression.exp_loc
                        "The closure value's constructor is not declared"))))
  in
  let callees =
    List.map constructors ~f:(fun ((p : producer), description) -> (description, p))
    |> List.dedup_and_sort
         ~compare:(fun ((a : Data_types.constructor_description), _) (b, _) ->
           String.compare a.cstr_name b.cstr_name)
  in
  let constructors =
    List.map constructors ~f:(fun ((p : producer), description) ->
        (p.expression, description))
  in
  let* externals =
    Result.all
      (List.mapi groups ~f:(fun index _ ->
           match
             Env.find_constructor_by_name
               (Longident.Lident (external_constructor index))
               env
           with
           | description -> Ok description
           | exception Stdlib.Not_found ->
               Report.internal at
                 "The closure type's external constructor is not declared"))
  in
  Ok { types; constructors; imports; callees; externals }

(** The bindings of the type variables of [pattern] that make it [actual]. *)
let rec matching env bindings pattern actual =
  let pattern = Ctype.expand_head env pattern and actual = Ctype.expand_head env actual in
  let equal a b = Ctype.is_equal env false [ a ] [ b ] in
  let all bindings xs ys =
    List.fold2_exn xs ys ~init:(Some bindings) ~f:(fun bindings x y ->
        Option.bind bindings ~f:(fun bindings -> matching env bindings x y))
  in
  match (Types.get_desc pattern, Types.get_desc actual) with
  | Tvar _, _ ->
      begin match List.Assoc.find bindings (Types.get_id pattern) ~equal:Int.equal with
      | Some bound -> Option.some_if (equal bound actual) bindings
      | None -> Some ((Types.get_id pattern, actual) :: bindings)
      end
  | Tarrow (l, a1, a2, _), Tarrow (m, b1, b2, _) when Poly.equal l m ->
      all bindings [ a1; a2 ] [ b1; b2 ]
  | Ttuple xs, Ttuple ys when List.length xs = List.length ys ->
      all bindings (List.map xs ~f:snd) (List.map ys ~f:snd)
  | Tconstr (p, xs, _), Tconstr (q, ys, _)
    when Path.same p q && List.length xs = List.length ys ->
      all bindings xs ys
  | _ -> Option.some_if (equal pattern actual) bindings

(** [typ] with the type variables that [substitution] binds, by their identities,
    replaced. *)
let rec substitute substitution typ =
  let again = substitute substitution in
  match Types.get_desc typ with
  | Tvar _ ->
      Option.value
        (List.Assoc.find substitution (Types.get_id typ) ~equal:Int.equal)
        ~default:typ
  | Tarrow (label, a, b, commutable) ->
      Btype.newgenty (Tarrow (label, again a, again b, commutable))
  | Ttuple components ->
      Btype.newgenty
        (Ttuple (List.map components ~f:(fun (label, t) -> (label, again t))))
  | Tconstr (path, arguments, _) ->
      Btype.newgenty (Tconstr (path, List.map arguments ~f:again, ref Types.Mnil))
  | Tpoly (t, []) -> again t
  | _ -> typ

(** The call [call] of the closure value [closure] written as a match on its variant, with
    a case calling each producer, if [closure]'s function type has a variant. *)
let dispatch ?delegate ?(inline = Fn.id) closures (call : Typedtree.expression)
    (closure : Typedtree.expression) args =
  let env = call.exp_env in
  let at = call.exp_loc in
  let variant =
    List.find_map closures.types ~f:(fun closure_type ->
        Option.bind (matching env [] closure_type.function_type closure.exp_type)
          ~f:(fun bindings ->
            Option.all
              (List.map (variables closure_type.function_type) ~f:(fun v ->
                   List.Assoc.find bindings v ~equal:Int.equal))
            |> Option.map ~f:(fun arguments -> (closure_type.declaration, arguments))))
  in
  Option.map variant ~f:(fun ((declaration : Typedtree.type_declaration), arguments) ->
      let path = Path.Pident declaration.typ_id in
      let variant_type = Ctype.newconstr path arguments in
      let pattern desc typ =
        {
          Typedtree.pat_desc = desc;
          pat_loc = at;
          pat_extra = [];
          pat_type = typ;
          pat_env = env;
          pat_attributes = [];
        }
      in
      let expression desc typ =
        { call with exp_desc = desc; exp_type = typ; exp_extra = []; exp_attributes = [] }
      in
      let uid = Shape.Uid.internal_not_actually_unique in
      let reference id typ (description : Types.value_description) =
        expression
          (Texp_ident
             ( Path.Pident id,
               Location.mkloc (Longident.Lident (Ident.name id)) at,
               description ))
          typ
      in
      let local id typ =
        reference id typ
          {
            Types.val_type = typ;
            val_kind = Val_reg;
            val_loc = at;
            val_attributes = [];
            val_uid = uid;
          }
      in
      let binding (pat : Typedtree.pattern) (value : Typedtree.expression) =
        {
          Typedtree.vb_pat = pat;
          vb_expr = value;
          vb_rec_kind = Dynamic;
          vb_attributes = [];
          vb_loc = at;
        }
      in
      (* The lambda [p]'s body, its parameters bound to the call's arguments and its
         captured variables to [variables], with its producer's type variables
         instantiated as the call's types and [payload] instantiate them; none for a call
         supplying other arguments than the lambda takes. *)
      let inlined (p : producer) variables payload =
        let values =
          List.filter_map args ~f:(function
            | Asttypes.Nolabel, Typedtree.Arg a -> Some a
            | _ -> None)
        in
        let match_all bindings owns actuals =
          List.fold2_exn owns actuals ~init:bindings ~f:(fun bindings own actual ->
              Option.bind bindings ~f:(fun bindings -> matching env bindings own actual))
        in
        match p.expression.exp_desc with
        | Texp_function (params, Tfunction_body body)
          when List.length values = List.length args ->
            let patterns =
              List.filter_map params ~f:(fun (param : Typedtree.function_param) ->
                  match (param.fp_kind, param.fp_arg_label) with
                  | Tparam_pat pattern, Nolabel -> Some pattern
                  | _ -> None)
            in
            let bindings =
              if
                List.length patterns <> List.length params
                || List.length values <> List.length patterns
              then None
              else
                match_all
                  (match_all (Some [])
                     (List.map p.supplied ~f:(fun a -> a.Typedtree.exp_type))
                     payload)
                  (body.exp_type :: List.map patterns ~f:(fun q -> q.pat_type))
                  (call.exp_type
                  :: List.map values ~f:(fun (a : Typedtree.expression) -> a.exp_type))
            in
            begin match bindings with
            | None -> None
            | Some bindings ->
                let vars =
                  List.concat_map
                    (p.expression.exp_type :: List.map p.supplied ~f:(fun a -> a.exp_type))
                    ~f:Ctype.free_variables
                  |> List.stable_dedup ~compare:(fun a b ->
                      Int.compare (Types.get_id a) (Types.get_id b))
                  |> List.filter ~f:(fun v ->
                      List.Assoc.mem bindings (Types.get_id v) ~equal:Int.equal)
                in
                let actuals =
                  List.map vars ~f:(fun v ->
                      List.Assoc.find_exn bindings (Types.get_id v) ~equal:Int.equal)
                in
                let substitution =
                  List.map2_exn vars actuals ~f:(fun v actual -> (Types.get_id v, actual))
                in
                let subst typ =
                  if List.is_empty substitution then typ else substitute substitution typ
                in
                let typed =
                  let expr (m : Tast_mapper.mapper) (e : Typedtree.expression) =
                    let e = Tast_mapper.default.expr m e in
                    { e with exp_type = subst e.exp_type }
                  in
                  let pat (type k) (m : Tast_mapper.mapper)
                      (q : k Typedtree.general_pattern) =
                    let q = Tast_mapper.default.pat m q in
                    { q with pat_type = subst q.pat_type }
                  in
                  { Tast_mapper.default with expr; pat }
                in
                let result = typed.expr typed (inline body) in
                let captured =
                  List.map2_exn (Option.value_exn p.lambda) variables
                    ~f:(fun id (own, typ) ->
                      ( typed.pat typed
                          (pattern
                             (Typedtree.Tpat_var
                                (id, Location.mkloc (Ident.name id) at, uid))
                             typ),
                        local own typ ))
                in
                let parameters =
                  List.map2_exn patterns values ~f:(fun pattern value ->
                      (typed.pat typed pattern, value))
                in
                Some
                  (List.fold_right (captured @ parameters) ~init:result
                     ~f:(fun (pattern, value) body ->
                       expression
                         (Texp_let (Nonrecursive, [ binding pattern value ], body))
                         call.exp_type))
            end
        | _ -> None
      in
      let assert_false () =
        let description = Env.find_constructor_by_name (Longident.Lident "false") env in
        expression
          (Texp_assert
             ( expression
                 (Texp_construct
                    (Location.mkloc (Longident.Lident "false") at, description, []))
                 Predef.type_bool,
               at ))
          call.exp_type
      in
      let case ((description : Data_types.constructor_description), (p : producer)) =
        let callee = p.callee in
        let payload =
          List.map description.cstr_args ~f:(fun argument ->
              match Types.get_desc description.cstr_res with
              | Tconstr (_, parameters, _) ->
                  Ctype.apply env parameters argument arguments
              | _ -> argument)
        in
        let variables =
          List.mapi payload ~f:(fun i typ ->
              (Ident.create_local (Printf.sprintf "captured_%d" i), typ))
        in
        let constructor =
          { description with cstr_res = variant_type; cstr_args = payload }
        in
        let lhs =
          pattern
            (Typedtree.Tpat_construct
               ( Location.mkloc (Longident.Lident description.cstr_name) at,
                 constructor,
                 List.map variables ~f:(fun (id, typ) ->
                     pattern
                       (Typedtree.Tpat_var (id, Location.mkloc (Ident.name id) at, uid))
                       typ),
                 None ))
            variant_type
        in
        let applied =
          List.map variables ~f:(fun (id, typ) ->
              (Asttypes.Nolabel, Typedtree.Arg (local id typ)))
          @ args
        in
        let argument_type = function
          | label, Typedtree.Arg (a : Typedtree.expression) -> Some (label, a.exp_type)
          | _, Typedtree.Omitted _ -> None
        in
        let callee_type =
          List.fold_right (List.filter_map applied ~f:argument_type) ~init:call.exp_type
            ~f:(fun (label, a) result ->
              Btype.newgenty (Tarrow (label, a, result, Types.commu_ok)))
        in
        let callee_value =
          match Env.find_value (Path.Pident callee) env with
          | description -> reference callee callee_type description
          | exception Stdlib.Not_found -> local callee callee_type
        in
        (* A lambda's body runs with its captured variables; a call supplying other
           arguments than it takes cannot reach it. *)
        let called =
          match p.lambda with
          | Some _ ->
              Option.value_or_thunk (inlined p variables payload) ~default:assert_false
          | None -> expression (Texp_apply (callee_value, applied)) call.exp_type
        in
        let producer =
          match p.lambda with
          | Some _ -> p.expression.exp_loc
          | None -> (
              match Env.find_value (Path.Pident callee) env with
              | description -> description.val_loc
              | exception Stdlib.Not_found -> at)
        in
        let rhs =
          match delegate with
          | Some (describes, through, _) when not (describes payload) -> through
          | Some (_, _, establish) ->
              (* The producer's instance of the specification, which the check uses. *)
              begin match
                establish ~producer
                  (List.map variables ~f:(fun (id, typ) -> local id typ))
              with
              | None -> called
              | Some (produced : Typedtree.expression) ->
                  let binding =
                    binding (pattern Typedtree.Tpat_any produced.exp_type) produced
                  in
                  expression (Texp_let (Nonrecursive, [ binding ], called)) call.exp_type
              end
          | None -> called
        in
        {
          Typedtree.c_lhs = Typedtree.as_computation_pattern lhs;
          c_cont = None;
          c_guard = None;
          c_rhs = rhs;
        }
      in
      let cases =
        List.filter closures.callees
          ~f:(fun ((description : Data_types.constructor_description), _) ->
            match Types.get_desc description.cstr_res with
            | Tconstr (p, _, _) -> Path.same p path
            | _ -> false)
      in
      (* A closure produced elsewhere satisfies no specification the call requires, but
         a library's, which the call then delegates to the library's function applying
         closures, as for the closures that the specification does not describe. *)
      let outside =
        match
          List.find closures.externals ~f:(fun description ->
              match Types.get_desc description.cstr_res with
              | Tconstr (p, _, _) -> Path.same p path
              | _ -> false)
        with
        | None -> []
        | Some description ->
            let constructor =
              {
                description with
                cstr_res = variant_type;
                cstr_args = [ Predef.type_int ];
              }
            in
            let false_ =
              let description =
                Env.find_constructor_by_name (Longident.Lident "false") env
              in
              expression
                (Texp_construct
                   (Location.mkloc (Longident.Lident "false") at, description, []))
                Predef.type_bool
            in
            [
              {
                Typedtree.c_lhs =
                  Typedtree.as_computation_pattern
                    (pattern
                       (Typedtree.Tpat_construct
                          ( Location.mkloc (Longident.Lident description.cstr_name) at,
                            constructor,
                            [ pattern Typedtree.Tpat_any Predef.type_int ],
                            None ))
                       variant_type);
                c_cont = None;
                c_guard = None;
                c_rhs =
                  (match delegate with
                  | Some (_, through, _) -> through
                  | None -> expression (Texp_assert (false_, at)) call.exp_type);
              };
            ]
      in
      expression
        (Texp_match (closure, List.map cases ~f:case @ outside, [], Total))
        call.exp_type)

(** [structure] with each producer written as its constructor, and the calls of closure
    values in the functions applying closures under a specification dispatched to their
    producers. *)
let rewrite ~chosen ~conformances closures (structure : Typedtree.structure) =
  let errors = ref [] in
  let described = ref [] in
  (* The mapper for code outside the functions applying closures, which an inlined
     lambda's body is. *)
  let elsewhere = ref Tast_mapper.default in
  (* Whether a library's specification, at the closure type [closure_type] with the other
     parameters [parameters], describes a closure of type [typ] capturing [payload]. *)
  let describes env (closure_type, parameters) typ payload =
    List.length payload = List.length parameters
    && Option.is_some
         (Option.bind (matching env [] closure_type typ) ~f:(fun bindings ->
              List.fold2_exn parameters payload ~init:(Some bindings)
                ~f:(fun bindings parameter captured ->
                  Option.bind bindings ~f:(fun bindings ->
                      matching env bindings parameter captured))))
  in
  (* The functions establishing a library's specification for the producers it
     describes, with their types and the specification's parameters. *)
  let produces =
    List.concat_map structure.str_items ~f:(fun item ->
        match item.str_desc with
        | Tstr_value (_, bindings) ->
            List.filter_map bindings ~f:(fun (binding : Typedtree.value_binding) ->
                match binding.vb_pat.pat_desc with
                | Tpat_var (id, _, _) when Closure_specs.is_produce (Ident.name id) ->
                    let conformance =
                      Closure_specs.conformance_prefix
                      ^ String.chop_prefix_exn (Ident.name id)
                          ~prefix:Closure_specs.produce_prefix
                    in
                    Option.map
                      (List.Assoc.find conformances conformance ~equal:String.equal)
                      ~f:(fun parameters -> (id, binding.vb_pat.pat_type, parameters))
                | _ -> None)
        | _ -> [])
  in
  (* The producer [e], built as [constructed] from the values [supplied], through the
     functions establishing the library specifications describing it, each passing the
     closure on; only with captured names or constants, which the calls repeat. *)
  let established (e : Typedtree.expression) constructed supplied =
    let simple (a : Typedtree.expression) =
      match a.exp_desc with Texp_ident _ | Texp_constant _ -> true | _ -> false
    in
    let payload = List.map supplied ~f:(fun (a : Typedtree.expression) -> a.exp_type) in
    let establish constructed (produce, scheme, _) =
      let args =
        List.map (constructed :: supplied) ~f:(fun a ->
            (Asttypes.Nolabel, Typedtree.Arg a))
      in
      let callee_type =
        List.fold_right args ~init:e.exp_type ~f:(fun (label, a) result ->
            match a with
            | Typedtree.Arg (a : Typedtree.expression) ->
                Btype.newgenty (Tarrow (label, a.exp_type, result, Types.commu_ok))
            | Omitted _ -> result)
      in
      let callee =
        {
          e with
          exp_desc =
            Texp_ident
              ( Path.Pident produce,
                Location.mkloc (Longident.Lident (Ident.name produce)) e.exp_loc,
                {
                  Types.val_type = scheme;
                  val_kind = Val_reg;
                  val_loc = e.exp_loc;
                  val_attributes = [];
                  val_uid = Shape.Uid.internal_not_actually_unique;
                } );
          exp_type = callee_type;
          exp_extra = [];
        }
      in
      { e with exp_desc = Texp_apply (callee, args); exp_extra = [] }
    in
    if List.for_all supplied ~f:simple then
      List.filter produces ~f:(fun (_, _, parameters) ->
          describes e.exp_env parameters e.exp_type payload)
      |> List.fold ~init:constructed ~f:establish
    else constructed
  in
  let expr (mapper : Tast_mapper.mapper) (e : Typedtree.expression) =
    match
      List.find closures.constructors ~f:(fun (producer, _) -> phys_equal producer e)
    with
    | None -> Tast_mapper.default.expr mapper e
    | Some (_, description) ->
        let supplied =
          match e.exp_desc with
          | Texp_apply (_, args) ->
              List.filter_map args ~f:(function
                | _, Typedtree.Arg a -> Some (mapper.expr mapper a)
                | _, Typedtree.Omitted _ -> None)
          | _ ->
              (* A lambda captures its variables. *)
              List.find_map closures.callees ~f:(fun (_, (p : producer)) ->
                  Option.some_if (phys_equal p.expression e) p.supplied)
              |> Option.value ~default:[]
        in
        let lid = Location.mkloc (Longident.Lident description.cstr_name) e.exp_loc in
        established e
          { e with exp_desc = Texp_construct (lid, description, supplied) }
          supplied
  in
  let mapper = { Tast_mapper.default with expr } in
  let arguments (mapper : Tast_mapper.mapper) args =
    List.map args ~f:(function
      | label, Typedtree.Arg a -> (label, Typedtree.Arg (mapper.expr mapper a))
      | argument -> argument)
  in
  (* Elsewhere, a call of a closure value is a call of the function applying closures
     under the one specification for its function type. *)
  let appliers =
    List.concat_map structure.str_items ~f:(fun item ->
        match item.str_desc with
        | Tstr_value (_, bindings) ->
            List.filter_map bindings ~f:(fun (binding : Typedtree.value_binding) ->
                match (binding.vb_pat.pat_desc, binding.vb_expr.exp_desc) with
                | ( Tpat_var (id, _, _),
                    Texp_function ({ fp_kind = Tparam_pat closure; _ } :: _, _) )
                  when Closure_specs.is_apply (Ident.name id) ->
                    Some
                      ( id,
                        closure.pat_type,
                        binding.vb_pat.pat_type,
                        not (Library_functors.is_stub binding) )
                | _ -> None)
        | _ -> [])
  in
  (* The call [e] of [closure] with [args] as a call of [applier], of type [scheme]: a
     function of the program or a member of a functor's parameter. *)
  let through_path (e : Typedtree.expression) (closure : Typedtree.expression) args
      (applier : Path.t) scheme =
    let args = (Asttypes.Nolabel, Typedtree.Arg closure) :: args in
    let callee_type =
      List.fold_right args ~init:e.exp_type ~f:(fun (label, a) result ->
          match a with
          | Typedtree.Arg (a : Typedtree.expression) ->
              Btype.newgenty (Tarrow (label, a.exp_type, result, Types.commu_ok))
          | Omitted _ -> result)
    in
    let callee =
      {
        closure with
        exp_desc =
          Texp_ident
            ( applier,
              Location.mkloc (Untypeast.lident_of_path applier) closure.exp_loc,
              {
                Types.val_type = scheme;
                val_kind = Val_reg;
                val_loc = closure.exp_loc;
                val_attributes = [];
                val_uid = Shape.Uid.internal_not_actually_unique;
              } );
        exp_type = callee_type;
        exp_extra = [];
      }
    in
    { e with exp_desc = Texp_apply (callee, args) }
  in
  let through e closure args applier scheme =
    through_path e closure args (Path.Pident applier) scheme
  in
  (* The members applying closures of the functor parameters in scope, by their paths, with
     their closure types and their types. *)
  let parameters = ref [] in
  let module_expr (mapper : Tast_mapper.mapper) (m : Typedtree.module_expr) =
    match m.mod_desc with
    | Tmod_functor (Named (Some id, _, parameter), _) ->
        let rec signature (mty : Types.module_type) =
          match mty with
          | Mty_signature items -> items
          | Mty_ident path -> (
              match Env.find_modtype_expansion path m.mod_env with
              | mty -> signature mty
              | exception Stdlib.Not_found -> [])
          | Mty_alias _ | Mty_functor _ -> []
        in
        let members =
          List.filter_map (signature parameter.mty_type) ~f:(function
            | Sig_value (member, description, _)
              when Closure_specs.is_apply (Ident.name member) -> begin
                let rec monomorphic typ =
                  match Types.get_desc typ with
                  | Tpoly (t, []) -> monomorphic t
                  | _ -> typ
                in
                match Types.get_desc (monomorphic description.val_type) with
                | Tarrow (_, closure_type, _, _) ->
                    Some
                      ( Path.Pdot (Pident id, Ident.name member),
                        monomorphic closure_type,
                        description.val_type )
                | _ -> None
              end
            | _ -> None)
        in
        let outer = !parameters in
        parameters := members @ outer;
        let m = Tast_mapper.default.module_expr mapper m in
        parameters := outer;
        m
    | _ -> Tast_mapper.default.module_expr mapper m
  in
  (* In a function applying closures, the call of its closure dispatches to producers; in
     one checking them against a library's specification, to those it describes, and the
     others to the library's function applying closures. *)
  let dispatching name (mapper : Tast_mapper.mapper) (e : Typedtree.expression) =
    match e.exp_desc with
    | Texp_apply (({ exp_desc = Texp_ident (Pident _, _, _); _ } as closure), args) ->
        let args = arguments mapper args in
        let delegate =
          Option.bind (List.Assoc.find conformances name ~equal:String.equal)
            ~f:(fun (closure_type, parameters) ->
              let library =
                Closure_specs.apply_prefix
                ^ String.chop_prefix_exn name ~prefix:Closure_specs.conformance_prefix
              in
              Option.map
                (List.find appliers ~f:(fun (applier, _, _, _) ->
                     String.equal (Ident.name applier) library))
                ~f:(fun (applier, _, scheme, _) ->
                  let establish ~producer captured =
                    let produced = established closure closure captured in
                    if phys_equal produced closure then None
                    else begin
                      described := producer :: !described;
                      Some produced
                    end
                  in
                  ( describes e.exp_env (closure_type, parameters) closure.exp_type,
                    through e closure args applier scheme,
                    establish )))
        in
        Option.value
          (dispatch ?delegate
             ~inline:(fun body -> !elsewhere.Tast_mapper.expr !elsewhere body)
             closures e closure args)
          ~default:(expr mapper e)
    | _ -> expr mapper e
  in
  let functions = not_closures structure in
  let applying (mapper : Tast_mapper.mapper) (e : Typedtree.expression) =
    match e.exp_desc with
    | Texp_apply (({ exp_desc = Texp_ident (Pident id, _, _); _ } as closure), args)
      when (not (List.mem functions id ~equal:Ident.same))
           && List.exists closures.types ~f:(fun closure_type ->
               Option.is_some
                 (matching e.exp_env [] closure_type.function_type closure.exp_type)) ->
        (* A functor's parameter's specifications come first. *)
        let members =
          List.filter !parameters ~f:(fun (path, closure_type, _) ->
              Option.is_some (matching e.exp_env [] closure_type closure.exp_type)
              && Option.for_all (chosen e.exp_loc)
                   ~f:(fun (name : Caravan_spec.Spec_ast.id) ->
                     String.equal (Path.last path)
                       (Closure_specs.apply_prefix ^ name.pid_str)))
        in
        (* The program's functions applying closures fitting the call. *)
        let fitting () =
          let fitting =
            List.filter appliers ~f:(fun (_, closure_type, _, _) ->
                Option.is_some (matching e.exp_env [] closure_type closure.exp_type))
          in
          match chosen e.exp_loc with
          | None ->
              (* The program's own specifications come before its libraries'. *)
              let own = List.filter fitting ~f:(fun (_, _, _, own) -> own) in
              if List.is_empty own then fitting else own
          | Some (name : Caravan_spec.Spec_ast.id) -> (
              match
                List.filter fitting ~f:(fun (applier, _, _, own) ->
                    let applier = Ident.name applier in
                    if own then
                      String.equal applier (Closure_specs.apply_prefix ^ name.pid_str)
                    else String.is_suffix applier ~suffix:("_" ^ name.pid_str))
              with
              | [] ->
                  errors :=
                    Report.error Type name.pid_loc
                      (Printf.sprintf "No closure specification %s describes this call"
                         name.pid_str)
                    :: !errors;
                  []
              | named -> named)
        in
        begin match members with
        | [ (member, _, scheme) ] ->
            through_path e closure (arguments mapper args) member scheme
        | _ :: _ :: _ -> expr mapper e
        | [] ->
            begin match fitting () with
            | [ (applier, _, scheme, _) ] ->
                through e closure (arguments mapper args) applier scheme
            | _ -> expr mapper e
            end
        end
    | _ -> expr mapper e
  in
  let value_binding (m : Tast_mapper.mapper) (binding : Typedtree.value_binding) =
    match binding.vb_pat.pat_desc with
    | Tpat_var (id, _, _)
      when Closure_specs.is_apply (Ident.name id)
           && not (Library_functors.is_stub binding)
           || Closure_specs.is_conformance (Ident.name id) -> begin
        described := [];
        let binding =
          Tast_mapper.default.value_binding
            { mapper with expr = dispatching (Ident.name id) }
            binding
        in
        (* A check of one producer against a library's specification fails at the
           producer's name, where no annotation lies. *)
        match (!described, binding.vb_expr.exp_desc) with
        | [ (producer : Location.t) ], Texp_function (params, Tfunction_body body) ->
            let at = { producer with loc_ghost = true } in
            {
              binding with
              vb_loc = at;
              vb_expr =
                {
                  binding.vb_expr with
                  exp_desc =
                    Texp_function (params, Tfunction_body { body with exp_loc = at });
                  exp_loc = at;
                };
            }
        | _ -> binding
      end
    | _ -> Tast_mapper.default.value_binding m binding
  in
  let is_applied (e : Typedtree.expression) =
    match e.exp_desc with
    | Texp_apply ({ exp_desc = Texp_ident (path, _, _); _ }, _) ->
        Closure_specs.is_apply (Path.last path)
    | _ -> false
  in
  (* A closure specification is named only at a call of a closure value. *)
  let applying_named (mapper : Tast_mapper.mapper) (e : Typedtree.expression) =
    let result = applying mapper e in
    begin match (e.exp_desc, chosen e.exp_loc) with
    | Texp_apply _, Some (name : Caravan_spec.Spec_ast.id) when not (is_applied result) ->
        errors :=
          Report.error Type name.pid_loc
            "A closure specification can be named only at a call of a closure value"
          :: !errors
    | _ -> ()
    end;
    result
  in
  let mapper = { mapper with expr = applying_named } in
  elsewhere := mapper;
  let mapper = { mapper with value_binding; module_expr } in
  let structure = mapper.structure mapper structure in
  match List.last !errors with Some error -> Error error | None -> Ok structure

(** The closure values of [structure], whose functions have the arities [arity], and
    [structure] with them written as constructors. [chosen at] is the closure
    specification that the call at [at] names. *)
let run ?(chosen = fun _ -> None) ?(conformances = []) ~arity
    (structure : Typedtree.structure) =
  let env = structure.str_final_env in
  (* A library's specification applies the closures that the program calls or produces. *)
  let library_appliers =
    List.filter_map structure.str_items ~f:(fun item ->
        match item.str_desc with
        | Tstr_value
            ( _,
              [
                ({
                   vb_pat = { pat_desc = Tpat_var (id, _, _); _ };
                   vb_expr =
                     {
                       exp_desc =
                         Texp_function ({ fp_kind = Tparam_pat closure; _ } :: _, _);
                       _;
                     };
                   _;
                 } as binding);
              ] )
          when (Closure_specs.is_apply (Ident.name id) && Library_functors.is_stub binding)
               || Closure_specs.is_conformance (Ident.name id)
               || Closure_specs.is_produce (Ident.name id) ->
            Some (item, closure.pat_type)
        | _ -> None)
  in
  (* A local library's closure type is one even where the program does not use it. *)
  let local typ =
    let rec root = function
      | Path.Pident id -> Some id
      | Pdot (path, _) | Papply (path, _) | Pextra_ty (path, _) -> root path
    in
    match Types.get_desc typ with
    | Tconstr (path, _, _) ->
        Option.exists (root path) ~f:(fun id ->
            let name = Ident.name id in
            not (String.equal name "Stdlib" || String.is_prefix name ~prefix:"Stdlib__"))
    | _ -> false
  in
  let library_appliers =
    List.map library_appliers ~f:(fun (item, typ) ->
        (item, Ctype.expand_head env typ, local typ))
  in
  let for_producers (item : Typedtree.structure_item) =
    match item.str_desc with
    | Tstr_value (_, [ { vb_pat = { pat_desc = Tpat_var (id, _, _); _ }; _ } ]) ->
        Closure_specs.is_conformance (Ident.name id)
        || Closure_specs.is_produce (Ident.name id)
    | _ -> false
  in
  let others =
    List.filter structure.str_items ~f:(fun item ->
        not
          (List.exists library_appliers ~f:(fun (applier, _, _) ->
               phys_equal applier item)))
  in
  let producers = producers ~arity { structure with str_items = others } in
  let excluded = not_closures structure in
  let called_types =
    let found = ref [] in
    let expr iterator (e : Typedtree.expression) =
      begin match e.exp_desc with
      | Texp_apply ({ exp_desc = Texp_ident (Pident id, _, _); exp_type; _ }, _)
        when not (List.mem excluded id ~equal:Ident.same) ->
          found := exp_type :: !found
      | _ -> ()
      end;
      Tast_iterator.default_iterator.expr iterator e
    in
    let iterator = { Tast_iterator.default_iterator with expr } in
    List.iter others ~f:(iterator.structure_item iterator);
    !found
  in
  let used function_type =
    List.exists called_types ~f:(fun typ ->
        Option.is_some (matching env [] function_type typ))
    || List.exists producers ~f:(fun p ->
        Option.is_some (matching env [] function_type p.expression.exp_type))
  in
  (* Checking and establishing a library's specification needs the program's producers. *)
  let produced function_type =
    List.exists producers ~f:(fun p ->
        Option.is_some (matching env [] function_type p.expression.exp_type))
  in
  let kept =
    List.filter_map library_appliers ~f:(fun (item, typ, local) ->
        Option.some_if
          (if for_producers item then produced typ else local || used typ)
          (item, typ))
  in
  let structure =
    {
      structure with
      str_items =
        List.filter structure.str_items ~f:(fun item ->
            not
              (List.exists library_appliers ~f:(fun (applier, _, _) ->
                   phys_equal applier item
                   && not (List.exists kept ~f:(fun (k, _) -> phys_equal k item)))));
    }
  in
  match (producers, kept) with
  | [], [] -> Ok (empty, structure)
  | producers, kept ->
      let declarations = ref [] in
      let type_declaration iterator (d : Typedtree.type_declaration) =
        declarations := d.typ_type :: !declarations;
        Tast_iterator.default_iterator.type_declaration iterator d
      in
      let iterator = { Tast_iterator.default_iterator with type_declaration } in
      iterator.structure iterator structure;
      let* closures =
        declare ~declarations:!declarations ~called:(List.map kept ~f:snd) env producers
      in
      Result.map (rewrite ~chosen ~conformances closures structure) ~f:(fun structure ->
          (closures, structure))

(** Whether the type [typ] uses a type named by one of [paths]. *)
let rec mentions paths typ =
  match Types.get_desc typ with
  | Tconstr (path, arguments, _) ->
      List.mem paths path ~equal:Path.same || List.exists arguments ~f:(mentions paths)
  | Tarrow (_, a, b, _) -> mentions paths a || mentions paths b
  | Ttuple components -> List.exists components ~f:(fun (_, t) -> mentions paths t)
  | Tpoly (t, _) -> mentions paths t
  | _ -> false

(** [definitions] with the closure types' declarations, each right after the last
    definition that its constructors' arguments use. *)
let ordered closures (definitions : Module_inventory.type_definition list) =
  let definition (closure : closure_type) =
    {
      Module_inventory.declaration = closure.declaration;
      namespace = [];
      paths = [ Path.Pident closure.declaration.typ_id ];
      field_substitution = Subst.identity;
    }
  in
  let arguments (closure : closure_type) =
    match closure.declaration.typ_type.type_kind with
    | Type_variant (constructors, _) ->
        List.concat_map constructors ~f:(fun c ->
            match c.cd_args with
            | Cstr_tuple arguments -> arguments
            | Cstr_record labels -> List.map labels ~f:(fun l -> l.ld_type))
    | _ -> []
  in
  let position closure =
    List.foldi definitions ~init:0
      ~f:(fun index position (d : Module_inventory.type_definition) ->
        let paths = Path.Pident d.declaration.typ_id :: d.paths in
        if List.exists (arguments closure) ~f:(mentions paths) then index + 1
        else position)
  in
  let placed =
    List.map closures.types ~f:(fun closure -> (position closure, definition closure))
  in
  let at index =
    List.filter_map placed ~f:(fun (position, closure) ->
        Option.some_if (position = index) closure)
  in
  let imports =
    List.map closures.imports ~f:(fun import ->
        {
          Module_inventory.declaration = import.imported;
          namespace = [];
          paths = [ Path.Pident import.imported.typ_id; import.original ];
          field_substitution = Subst.identity;
        })
  in
  List.concat (List.mapi definitions ~f:(fun index d -> at index @ [ d ]))
  @ at (List.length definitions)
  @ imports

(** The name of [path] without the standard library's module prefixes. *)
let external_name = Datatypes.standard_name
