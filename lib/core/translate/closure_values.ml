(** Closure values: partial applications of the program's functions used as values, in
    data or as results, rather than passed for callbacks. Each function type of such
    values is represented by a variant with a constructor per producing function, whose
    arguments are the values the partial application supplies. *)

open Base

let ( let* ) = Result.( >>= )

type producer = {
  expression : Typedtree.expression;
  callee : Ident.t;
  supplied : Typedtree.expression list;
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
}

let empty = { types = []; constructors = []; imports = [] }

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

(** The partial applications in [structure] used as values: all but those passed directly
    to a call, which are callbacks. *)
let producers ~arity (structure : Typedtree.structure) =
  let found = ref [] in
  let rec visit (iterator : Tast_iterator.iterator) (e : Typedtree.expression) =
    match (partial ~arity e, e.exp_desc) with
    | Some (callee, supplied), _ ->
        found := { expression = e; callee; supplied } :: !found;
        List.iter supplied ~f:(iterator.expr iterator)
    | None, Texp_apply (callee, args) ->
        iterator.expr iterator callee;
        List.iter args ~f:(function
          | _, Typedtree.Arg a ->
              begin match partial ~arity a with
              | Some (_, supplied) -> List.iter supplied ~f:(iterator.expr iterator)
              | None -> iterator.expr iterator a
              end
          | _, Typedtree.Omitted _ -> ())
    | None, _ -> Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with expr = visit } in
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

(** The variant declarations for [producers], one per function type up to renaming of its
    type variables, typed in [env]. *)
let declare ?(declarations = []) env (producers : producer list) =
  let* () =
    Result.all_unit
      (List.map producers ~f:(fun p ->
           let own = variables p.expression.exp_type in
           if
             List.for_all p.supplied ~f:(fun a ->
                 List.for_all (variables a.Typedtree.exp_type) ~f:(fun v ->
                     List.mem own v ~equal:Int.equal))
           then Ok ()
           else
             Report.unsupported p.expression.exp_loc
               "A closure value capturing values of types that its function type does \
                not determine"))
  in
  let groups =
    List.fold producers ~init:[] ~f:(fun groups p ->
        let same (typ, _) = Ctype.is_equal env true [ typ ] [ p.expression.exp_type ] in
        match List.find groups ~f:same with
        | Some _ ->
            List.map groups ~f:(fun ((typ, members) as group) ->
                if same group then (typ, p :: members) else (typ, members))
        | None -> (p.expression.exp_type, [ p ]) :: groups)
    |> List.rev_map ~f:(fun (typ, members) -> (typ, List.rev members))
  in
  let constructor index (p : producer) =
    Printf.sprintf "Caravan_closure_%d_%s_%d" index (Ident.name p.callee)
      (List.length p.supplied)
  in
  let declaration index (function_type, members) =
    let parameters = variables function_type in
    let names = List.mapi parameters ~f:(fun i v -> (v, "v" ^ Int.to_string i)) in
    let members =
      List.dedup_and_sort members ~compare:(fun a b ->
          String.compare (constructor index a) (constructor index b))
    in
    let case (p : producer) =
      (* The producer's variables, named as the family's that they stand for. *)
      let renaming =
        List.zip_exn (variables p.expression.exp_type) parameters
        |> List.map ~f:(fun (own, family) ->
            (own, List.Assoc.find_exn names family ~equal:Int.equal))
      in
      Ast_helper.Type.constructor
        (Location.mknoloc (constructor index p))
        ~args:
          (Pcstr_tuple
             (List.map p.supplied ~f:(fun a -> source_type renaming a.Typedtree.exp_type)))
    in
    Ast_helper.Type.mk
      ~params:
        (List.map names ~f:(fun (_, name) ->
             (Ast_helper.Typ.var name, (Asttypes.NoVariance, Asttypes.NoInjectivity))))
      ~kind:(Ptype_variant (List.map members ~f:case))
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
                  | description -> Ok (p.expression, description)
                  | exception Stdlib.Not_found ->
                      Report.internal p.expression.exp_loc
                        "The closure value's constructor is not declared"))))
  in
  Ok { types; constructors; imports }

(** [structure] with each producer written as its constructor. *)
let rewrite closures (structure : Typedtree.structure) =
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
          | _ -> []
        in
        let lid = Location.mkloc (Longident.Lident description.cstr_name) e.exp_loc in
        { e with exp_desc = Texp_construct (lid, description, supplied) }
  in
  let mapper = { Tast_mapper.default with expr } in
  mapper.structure mapper structure

(** The closure values of [structure], whose functions have the arities [arity], and
    [structure] with them written as constructors. *)
let run ~arity (structure : Typedtree.structure) =
  match producers ~arity structure with
  | [] -> Ok (empty, structure)
  | producers ->
      let declarations = ref [] in
      let type_declaration iterator (d : Typedtree.type_declaration) =
        declarations := d.typ_type :: !declarations;
        Tast_iterator.default_iterator.type_declaration iterator d
      in
      let iterator = { Tast_iterator.default_iterator with type_declaration } in
      iterator.structure iterator structure;
      let* closures =
        declare ~declarations:!declarations structure.str_final_env producers
      in
      Ok (closures, rewrite closures structure)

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
let external_name path =
  let name = Path.name path in
  let name = Option.value (String.chop_prefix name ~prefix:"Stdlib.") ~default:name in
  Option.value (String.chop_prefix name ~prefix:"Stdlib__") ~default:name

(** [library] without the values whose types use a type that closure values import: the
    library models it differently. *)
let without_imported_values closures (library : Library_modules.t) =
  let imported =
    List.map closures.imports ~f:(fun import -> external_name import.original)
  in
  let rec uses typ =
    match Types.get_desc typ with
    | Tconstr (path, arguments, _) ->
        List.mem imported (external_name path) ~equal:String.equal
        || List.exists arguments ~f:uses
    | Tarrow (_, a, b, _) -> uses a || uses b
    | Ttuple components -> List.exists components ~f:(fun (_, t) -> uses t)
    | Tpoly (t, _) -> uses t
    | _ -> false
  in
  if List.is_empty imported then library
  else
    {
      library with
      signature =
        {
          library.signature with
          signature_values =
            List.filter library.signature.signature_values
              ~f:(fun (_, (value : Module_inventory.signature_value)) ->
                not (uses value.declaration.val_val.val_type));
        };
    }
