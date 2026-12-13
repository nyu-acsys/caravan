(** OCaml's variant types as Raven data types. Raven declares a data type's constructors
    and destructors in the scope of the type, so each type gets a module of its own, named
    as the type, capitalized as Raven's type names are, with the type [T]. OCaml's lists
    and options are Raven's [List] and [Option], which Raven instantiates for their
    element types.

    A record type with a mutable field is a reference instead, with a Raven field per
    OCaml field, identified by its type and label; so is a ref cell, with a field per type
    of contents, as [ref_Int_contents]. A record type without a mutable field is a data
    type with one constructor, named as the type. *)

open Base
module R = Raven_api

let ( let* ) = Result.( >>= )
let loc (l : Location.t) = R.Loc.make l.loc_start l.loc_end

(** Length framing separates components even when a source name contains separators. *)
let framed components =
  Int.to_string (List.length components)
  ^ "$"
  ^ String.concat
      (List.map components ~f:(fun component ->
           Int.to_string (String.length component) ^ "$" ^ component))

let record_field_name record label = "record$" ^ framed [ record; label ]

type field = {
  label : string;
  raven_field : string;
  typ : Types.type_expr;
  generic : bool;
  constructor : string option;
}

type inline_record = {
  record_parameters : Types.type_expr list;
  record_fields : field list;
}

type ctor = {
  ocaml : string;
  raven : string;
  fields : string list;
  args : Types.type_expr list;
  inline_record : inline_record option;
}

type collection_kind = Sequence | FinSet | Set | Map

type family = {
  worker : string;
  member : string;
  dictionary : string;
  scope : string list;
  argument_projection : int list option;
      (** Source type arguments supplying the worker's dictionaries, in worker order. *)
}

let project_family_arguments family arguments =
  match family.argument_projection with
  | None -> Some arguments
  | Some positions -> Option.all (List.map positions ~f:(List.nth arguments))

type family_instance = {
  family_namespace : string list;
  family_worker : string;
  family_arguments : string list;
  family_name : string;
}

type witness = Indexed_types.t

type t = {
  id : Ident.t option;  (** [None] for Raven's [List] and [Option]. *)
  paths : Path.t list;  (** Other paths naming the same implementation type. *)
  variable : Types.type_expr option;  (** A scheme-local source type variable binding. *)
  callback : Types.type_expr option;
      (** The function type of a callback parameter, whose environment type this is. *)
  closure : Types.type_expr option;
      (** The function type of closure values, which this variant represents. *)
  module_name : string;
  module_path : string list option;
  cell_namespace : string list option;
  ctors : ctor list;
  heap : field list option;  (** The fields of a record type with a mutable field. *)
  parameters : Types.type_expr list;
  alias : Types.type_expr option;  (** The type that an abbreviation stands for. *)
  collection : collection_kind option;
  mathematical_integer : bool;
  mathematical : bool;
      (** A logical model whose carrier is not a runtime value domain. *)
  empty : bool;  (** An empty source variant, represented by an inhabited carrier. *)
  value_constraint : Qualified_name.t option;
      (** An abstract source-value domain, distinct from mathematical carrier validity. *)
  domain_scope : string list option;
      (** The lexical scope containing parameters used by this value representation. *)
  family : family option;
  atomic_procedure : string option;
  atomic_context : Execution_contract.context_layout;
  backend_type : Qualified_name.t option;
  library : Path.t option;
      (** The path of an abstract type that a library declares, trusted: Raven's [T] of a
          module with no definition of it. *)
  witness : witness option;
  gadt : Indexed_types.t option;
  unboxed : bool;
  extension_keys : (Shape.Uid.t * string) list;
      (** For [exn]: the key of each declared exception, its constructor's [ocaml]. *)
  extension_aliases : (Path.t * string) list;
  at : Location.t;
}

let list =
  {
    id = None;
    paths = [];
    variable = None;
    callback = None;
    closure = None;
    module_name = "List";
    ctors =
      [
        { ocaml = "[]"; raven = "nil"; fields = []; args = []; inline_record = None };
        {
          ocaml = "::";
          raven = "::";
          fields = [ "hd"; "tl" ];
          args = [];
          inline_record = None;
        };
      ];
    heap = None;
    parameters = [];
    alias = None;
    collection = None;
    mathematical_integer = false;
    mathematical = false;
    empty = false;
    value_constraint = None;
    domain_scope = None;
    family = None;
    atomic_procedure = None;
    atomic_context = Execution_contract.No_context;
    witness = None;
    gadt = None;
    unboxed = false;
    extension_keys = [];
    extension_aliases = [];
    backend_type = None;
    module_path = None;
    cell_namespace = None;
    library = None;
    at = Location.none;
  }

let option =
  {
    id = None;
    paths = [];
    variable = None;
    callback = None;
    closure = None;
    module_name = "Option";
    ctors =
      [
        { ocaml = "None"; raven = "none"; fields = []; args = []; inline_record = None };
        {
          ocaml = "Some";
          raven = "some";
          fields = [ "value" ];
          args = [];
          inline_record = None;
        };
      ];
    heap = None;
    parameters = [];
    alias = None;
    collection = None;
    mathematical_integer = false;
    mathematical = false;
    empty = false;
    value_constraint = None;
    domain_scope = None;
    family = None;
    atomic_procedure = None;
    atomic_context = Execution_contract.No_context;
    witness = None;
    gadt = None;
    unboxed = false;
    extension_keys = [];
    extension_aliases = [];
    backend_type = None;
    module_path = None;
    cell_namespace = None;
    library = None;
    at = Location.none;
  }

let rec type_variables variables t =
  match Types.get_desc t with
  | Tvar _ -> t :: variables
  | _ -> Btype.fold_type_expr type_variables variables t

(** The witness that [decl], a GADT, declares. Its constructors are constant; a parameter
    is ordinary when it is a variable in every constructor's result, distinct from the
    earlier ordinary ones, and an index otherwise, its types mentioning only the ordinary
    variables. *)
let witness_of_declaration (decl : Typedtree.type_declaration) cds =
  let unsupported at = Report.unsupported at "A GADT beyond constant witnesses" in
  let* metadata = Indexed_types.analyze decl cds in
  let* () =
    if
      metadata.constant
      && not
           (List.exists metadata.roles ~f:(function
             | Constructor_index -> true
             | _ -> false))
    then Ok ()
    else unsupported decl.typ_loc
  in
  let* () =
    List.fold_result metadata.results ~init:() ~f:(fun () (_, arguments) ->
        let ordinary = Indexed_types.parameters metadata arguments in
        let index_types =
          List.filter_map (List.zip_exn metadata.indices arguments)
            ~f:(fun (index, typ) -> Option.some_if index typ)
        in
        if
          List.for_all (List.fold index_types ~init:[] ~f:type_variables) ~f:(fun typ ->
              List.exists ordinary ~f:(Types.eq_type typ))
        then Ok ()
        else unsupported decl.typ_loc)
  in
  Ok metadata

(** Whether [decl] declares a GADT witness. *)
let is_witness_declaration (decl : Typedtree.type_declaration) =
  match decl.typ_kind with
  | Ttype_variant cds ->
      List.exists cds ~f:(fun cd -> Option.is_some cd.Typedtree.cd_res)
      && Result.is_ok (witness_of_declaration decl cds)
  | _ -> false

(** The function type of [decl] if it is an unboxed record of one immutable function, as
    Kcas's [{ tx : xt:'x Xt.t -> 'a }]: Caravan treats it as that function. *)
let function_wrapper (decl : Typedtree.type_declaration) =
  match decl.typ_kind with
  | Ttype_record [ ({ ld_mutable = Immutable; _ } as ld) ]
    when List.exists decl.typ_attributes ~f:(fun attribute ->
             List.mem
               [ "unboxed"; "ocaml.unboxed" ]
               attribute.Parsetree.attr_name.txt ~equal:String.equal) -> begin
      let typ =
        match Types.get_desc ld.ld_type.ctyp_type with
        | Tpoly (t, []) -> t
        | _ -> ld.ld_type.ctyp_type
      in
      match Types.get_desc typ with Tarrow _ -> Some typ | _ -> None
    end
  | _ -> None

(** Whether [typ] is a type that [function_wrapper] treats as its function. *)
let wraps_function env (typ : Types.type_expr) =
  match Types.get_desc typ with
  | Tconstr (path, _, _) -> (
      match Env.find_type path env with
      | {
       type_kind =
         Type_record ([ { ld_mutable = Immutable; ld_type; _ } ], Record_unboxed _);
       _;
      } -> (
          match Types.get_desc ld_type with
          | Tarrow _ -> true
          | Tpoly (t, []) -> (
              match Types.get_desc t with Tarrow _ -> true | _ -> false)
          | _ -> false)
      | _ -> false
      | exception Stdlib.Not_found -> false)
  | _ -> false

(** The data type that [decl] declares, if it is a variant type. A GADT witness declares
    its constructors as a data type without parameters, the witness's tags. *)
let of_declaration (decl : Typedtree.type_declaration) : (t, Report.error) Result.t =
  let at = decl.typ_loc in
  match decl.typ_kind with
  | Ttype_record _ when Option.is_some (function_wrapper decl) ->
      Ok
        {
          list with
          id = Some decl.typ_id;
          paths = [];
          module_name = String.capitalize decl.typ_name.txt;
          ctors = [];
          parameters =
            List.map decl.typ_params ~f:(fun (parameter, _) -> parameter.ctyp_type);
          alias = function_wrapper decl;
          at;
        }
  | Ttype_variant cds ->
      let indexed = List.exists cds ~f:(fun cd -> Option.is_some cd.Typedtree.cd_res) in
      let* gadt =
        if indexed then Result.map (Indexed_types.analyze decl cds) ~f:Option.some
        else Ok None
      in
      let witness =
        Result.ok (witness_of_declaration decl cds) |> Option.filter ~f:(fun _ -> indexed)
      in
      let* () =
        match (gadt, witness) with
        | Some metadata, None
          when List.exists metadata.roles ~f:(function Value_index -> true | _ -> false)
          ->
            Report.unsupported at "A GADT beyond constant witnesses"
        | _ -> Ok ()
      in
      let ctor (cd : Typedtree.constructor_declaration) =
        let canonical typ =
          match gadt with
          | None -> typ
          | Some metadata ->
              let source =
                Indexed_types.parameters metadata
                  (List.Assoc.find_exn metadata.results
                     (String.uncapitalize cd.cd_name.txt)
                     ~equal:String.equal)
              in
              let target = Indexed_types.parameters metadata decl.typ_type.type_params in
              let rec replace typ =
                match
                  List.find (List.zip_exn source target) ~f:(fun (original, _) ->
                      Types.eq_type original typ)
                with
                | Some (_, target) -> target
                | None ->
                    begin match Types.get_desc typ with
                    | Tvar _ | Tunivar _ -> typ
                    | description ->
                        Btype.newgenty (Compiler_types.map_desc replace description)
                    end
              in
              replace typ
        in
        match cd.cd_args with
        | Cstr_tuple cts ->
            let raven = String.uncapitalize cd.cd_name.txt in
            Ok
              {
                ocaml = cd.cd_name.txt;
                raven;
                fields = List.mapi cts ~f:(fun i _ -> Printf.sprintf "%s_%d" raven i);
                args = List.map cts ~f:(fun ct -> canonical ct.Typedtree.ctyp_type);
                inline_record = None;
              }
        | Cstr_record labels ->
            let* () =
              if
                List.exists labels ~f:(fun label ->
                    Poly.equal label.Typedtree.ld_mutable Mutable)
              then Ok ()
              else Report.unsupported cd.cd_loc "An immutable inline constructor record"
            in
            let* description =
              match
                List.find
                  (Datarepr.constructors_of_type ~current_unit:None
                     (Path.Pident decl.typ_id) decl.typ_type) ~f:(fun (id, _) ->
                    Ident.same id cd.cd_id)
              with
              | Some (_, description) -> Ok description
              | None -> Report.unsupported cd.cd_loc "This inline constructor record"
            in
            let* parameters =
              match description.Data_types.cstr_inlined with
              | Some record -> Ok (List.map record.Types.type_params ~f:canonical)
              | None -> Report.unsupported cd.cd_loc "This inline constructor record"
            in
            let fields =
              List.map labels ~f:(fun label ->
                  let typ = canonical label.Typedtree.ld_type.ctyp_type in
                  {
                    label = label.ld_name.txt;
                    raven_field =
                      record_field_name
                        (decl.typ_name.txt ^ "$" ^ cd.cd_name.txt)
                        label.ld_name.txt;
                    typ;
                    generic = not (List.is_empty (type_variables [] typ));
                    constructor = Some cd.cd_name.txt;
                  })
            in
            Ok
              {
                ocaml = cd.cd_name.txt;
                raven = String.uncapitalize cd.cd_name.txt;
                fields = [ String.uncapitalize cd.cd_name.txt ^ "_record" ];
                args =
                  [
                    Ctype.newconstr
                      (Path.Pextra_ty (Path.Pident decl.typ_id, Pcstr_ty cd.cd_name.txt))
                      parameters;
                  ];
                inline_record =
                  Some { record_parameters = parameters; record_fields = fields };
              }
      in
      let* ctors = Result.all (List.map cds ~f:ctor) in
      Ok
        {
          id = Some decl.typ_id;
          paths = [];
          variable = None;
          callback = None;
          closure = None;
          module_name = String.capitalize decl.typ_name.txt;
          ctors;
          heap = None;
          parameters =
            (if Option.is_some witness then []
             else List.map decl.typ_params ~f:(fun (parameter, _) -> parameter.ctyp_type));
          alias = None;
          collection = None;
          mathematical_integer = false;
          mathematical = false;
          empty = List.is_empty cds;
          value_constraint = None;
          domain_scope = None;
          family = None;
          atomic_procedure = None;
          atomic_context = Execution_contract.No_context;
          witness;
          gadt;
          unboxed =
            List.exists decl.typ_attributes ~f:(fun attribute ->
                List.mem
                  [ "unboxed"; "ocaml.unboxed" ]
                  attribute.Parsetree.attr_name.txt ~equal:String.equal);
          extension_keys = [];
          extension_aliases = [];
          backend_type = None;
          module_path = None;
          cell_namespace = None;
          library = None;
          at;
        }
  | Ttype_record lds ->
      let name = decl.typ_name.txt in
      let labels =
        List.map lds ~f:(fun (ld : Typedtree.label_declaration) -> ld.ld_name.txt)
      in
      let types =
        List.map lds ~f:(fun (ld : Typedtree.label_declaration) ->
            match Types.get_desc ld.ld_type.ctyp_type with
            | Tpoly (t, []) -> t
            | _ -> ld.ld_type.ctyp_type)
      in
      let is_mutable (ld : Typedtree.label_declaration) =
        match ld.ld_mutable with Mutable -> true | Immutable -> false
      in
      let heap, ctors =
        if List.exists lds ~f:is_mutable then
          ( Some
              (List.map2_exn labels types ~f:(fun label typ ->
                   {
                     label;
                     raven_field = record_field_name name label;
                     typ;
                     generic = not (List.is_empty (type_variables [] typ));
                     constructor = None;
                   })),
            [] )
        else
          ( None,
            [
              {
                ocaml = "";
                raven = String.uncapitalize name;
                fields = labels;
                args = types;
                inline_record = None;
              };
            ] )
      in
      Ok
        {
          id = Some decl.typ_id;
          paths = [];
          variable = None;
          callback = None;
          closure = None;
          module_name = String.capitalize name;
          ctors;
          heap;
          parameters =
            List.map decl.typ_params ~f:(fun (parameter, _) -> parameter.ctyp_type);
          alias = None;
          collection = None;
          mathematical_integer = false;
          mathematical = false;
          empty = false;
          value_constraint = None;
          domain_scope = None;
          family = None;
          atomic_procedure = None;
          atomic_context = Execution_contract.No_context;
          witness = None;
          gadt = None;
          unboxed = false;
          extension_keys = [];
          extension_aliases = [];
          backend_type = None;
          module_path = None;
          cell_namespace = None;
          library = None;
          at;
        }
  | Ttype_abstract when Option.is_some decl.typ_manifest ->
      Ok
        {
          id = Some decl.typ_id;
          paths = [];
          variable = None;
          callback = None;
          closure = None;
          module_name = String.capitalize decl.typ_name.txt;
          ctors = [];
          heap = None;
          parameters =
            List.map decl.typ_params ~f:(fun (parameter, _) -> parameter.ctyp_type);
          alias = Option.map decl.typ_manifest ~f:(fun ct -> ct.ctyp_type);
          collection = None;
          mathematical_integer = false;
          mathematical = false;
          empty = false;
          value_constraint = None;
          domain_scope = None;
          family = None;
          atomic_procedure = None;
          atomic_context = Execution_contract.No_context;
          witness = None;
          gadt = None;
          unboxed = false;
          extension_keys = [];
          extension_aliases = [];
          backend_type = None;
          module_path = None;
          cell_namespace = None;
          library = None;
          at;
        }
  | Ttype_abstract -> Report.unsupported at "A type with parameters"
  | _ -> Report.unsupported at "This type definition"

(** Adds paths naming the same implementation type. *)
let with_paths (d : t) paths =
  let paths =
    List.fold paths ~init:d.paths ~f:(fun paths path ->
        if List.mem paths path ~equal:Path.same then paths else paths @ [ path ])
  in
  { d with paths }

(** Uses the allocated Raven name for the type and its record fields. *)
let with_name (d : t) module_name =
  let record_name = String.uncapitalize module_name in
  let ctors =
    List.map d.ctors ~f:(fun c ->
        let c = if String.is_empty c.ocaml then { c with raven = record_name } else c in
        {
          c with
          inline_record =
            Option.map c.inline_record ~f:(fun record ->
                {
                  record with
                  record_fields =
                    List.map record.record_fields ~f:(fun field ->
                        {
                          field with
                          raven_field =
                            record_field_name (record_name ^ "$" ^ c.ocaml) field.label;
                        });
                });
        })
  in
  let heap =
    Option.map d.heap ~f:(fun fields ->
        List.map fields ~f:(fun f ->
            { f with raven_field = record_field_name record_name f.label }))
  in
  let value_constraint =
    Option.map d.value_constraint ~f:(fun constraint_ ->
        if List.equal String.equal constraint_.Qualified_name.path [ d.module_name ] then
          { constraint_ with path = [ module_name ] }
        else constraint_)
  in
  { d with module_name; ctors; heap; value_constraint }

let declares (d : t) (p : Path.t) =
  (match (d.id, p) with Some id, Pident id' -> Ident.same id id' | _ -> false)
  || Option.exists d.library ~f:(Path.same p)
  || List.mem d.paths p ~equal:Path.same

(** The abstract type [name] of the library [library], the module with the identifier
    [library_id], declared at [at]. *)
let library_type ~library ~library_id ~at name =
  {
    id = None;
    paths = [];
    variable = None;
    callback = None;
    closure = None;
    module_name = library ^ "_" ^ name;
    ctors = [];
    heap = None;
    parameters = [];
    alias = None;
    collection = None;
    mathematical_integer = false;
    mathematical = false;
    empty = false;
    value_constraint = None;
    domain_scope = None;
    family = None;
    atomic_procedure = None;
    atomic_context = Execution_contract.No_context;
    witness = None;
    gadt = None;
    unboxed = false;
    extension_keys = [];
    extension_aliases = [];
    backend_type = None;
    module_path = None;
    cell_namespace = None;
    library = Some (Path.Pdot (Pident library_id, name));
    at;
  }

(** Keeps a logical datatype's mathematical carrier unrestricted. *)
let with_mathematical_domain (d : t) = { d with mathematical = true }

(** Gives an imported runtime type its unknown source-value domain. *)
let with_abstract_domain (d : t) =
  {
    d with
    value_constraint =
      Some Qualified_name.{ path = [ d.module_name ]; name = "ocaml_value" };
  }

(** A nominal proof resource, represented by the instantiated Raven module's type. *)
let resource_type ~name ~module_id ~at =
  { (library_type ~library:name ~library_id:module_id ~at "t") with module_name = name }

(** Binds a generalized variable directly to its worker's value dictionary. *)
let variable_type ~variable ~owner ~parameter ~at =
  let path = owner @ [ parameter ] in
  {
    list with
    variable = Some variable;
    module_name = parameter;
    module_path = Some path;
    ctors = [];
    backend_type = Some Qualified_name.{ path; name = "Carrier" };
    value_constraint = Some Qualified_name.{ path; name = "holds" };
    domain_scope = Some owner;
    at;
  }

(** The environment type [backend] of a callback parameter of function type [typ]. *)
let callback_type ~typ ~backend ~at =
  {
    list with
    variable = None;
    callback = Some typ;
    closure = None;
    module_name = backend.Qualified_name.name;
    module_path = None;
    ctors = [];
    backend_type = Some backend;
    value_constraint = None;
    at;
  }

(** A locally abstract type stands for the generalized variable of its name. *)
let bind_local_variable environment (data : t) =
  match Option.map data.variable ~f:Types.get_desc with
  | Some (Tunivar (Some name)) ->
      begin match Env.find_type_by_name (Longident.Lident name) environment with
      | Pident id, _ -> { data with id = Some id }
      | _ -> data
      | exception Stdlib.Not_found -> data
      end
  | _ -> data

let parameter_type ~parameter ~name ~declaration ~backend =
  {
    (library_type ~library:"Parameter" ~library_id:parameter
       ~at:declaration.Typedtree.typ_loc name)
    with
    id = Some declaration.typ_id;
    backend_type = Some backend;
    parameters =
      List.map declaration.typ_params ~f:(fun (parameter, _) -> parameter.ctyp_type);
    alias = Option.map declaration.typ_manifest ~f:(fun t -> t.Typedtree.ctyp_type);
  }

let atomic_carrier ~loc ~context procedure =
  let raw =
    R.Type.atomic_token ~loc
      (Qualified_name.raven ~loc (Qualified_name.of_string procedure))
  in
  match Execution_contract.context_types ~loc context with
  | [] -> raw
  | fields -> R.Type.tuple ~loc (raw :: fields)

(** A nominal proof token for an existing atomic procedure. *)
let atomic_token ?(context = Execution_contract.No_context) ~path ~procedure ~at () =
  {
    list with
    id = None;
    module_name = procedure ^ "_token";
    ctors = [];
    library = Some path;
    atomic_procedure = Some procedure;
    atomic_context = context;
    at;
  }

(** A specification-only collection, declared as [id]. *)
let collection id kind =
  let module_name =
    match kind with Sequence -> "Seq" | FinSet -> "FinSet" | Set -> "Set" | Map -> "Map"
  in
  {
    id = Some id;
    paths = [];
    variable = None;
    callback = None;
    closure = None;
    module_name;
    ctors = [];
    heap = None;
    parameters = [];
    alias = None;
    collection = Some kind;
    mathematical_integer = false;
    mathematical = false;
    empty = false;
    value_constraint = None;
    domain_scope = None;
    family = None;
    atomic_procedure = None;
    atomic_context = Execution_contract.No_context;
    witness = None;
    gadt = None;
    unboxed = false;
    extension_keys = [];
    extension_aliases = [];
    backend_type = None;
    module_path = None;
    cell_namespace = None;
    library = None;
    at = Location.none;
  }

(** The unbounded integer type of specifications. *)
let logical_integer id =
  {
    list with
    id = Some id;
    module_name = "Int";
    ctors = [];
    alias = Some Predef.type_int;
    mathematical_integer = true;
  }

let sequence id = collection id Sequence
let is_sequence (d : t) = match d.collection with Some Sequence -> true | _ -> false

(** The data type of the type constructor [p]: one of [types], a list or an option. *)
let all_fields data =
  Option.value data.heap ~default:[]
  @ List.concat_map data.ctors ~f:(fun constructor ->
      Option.value_map constructor.inline_record ~default:[] ~f:(fun record ->
          record.record_fields))

let runtime_parameters data =
  match (data.gadt, data.witness) with
  | Some metadata, None -> Indexed_types.parameters metadata data.parameters
  | _ -> data.parameters

let rec find (types : t list) (p : Path.t) =
  if Path.same p Predef.path_list then Some list
  else if Path.same p Predef.path_option then Some option
  else
    match (List.find types ~f:(fun d -> declares d p), p) with
    | Some data, _ -> Some data
    | None, Pextra_ty (parent, Pcstr_ty name) ->
        Option.bind (find types parent) ~f:(fun owner ->
            Option.bind
              (List.find owner.ctors ~f:(fun ctor -> String.equal ctor.ocaml name))
              ~f:(fun constructor ->
                Option.map constructor.inline_record ~f:(fun record ->
                    {
                      owner with
                      id = None;
                      paths = [ p ];
                      library = None;
                      module_name = owner.module_name ^ "$" ^ name;
                      parameters = record.record_parameters;
                      ctors = [];
                      heap = Some record.record_fields;
                      gadt = None;
                      witness = None;
                      unboxed = false;
                      family = None;
                      backend_type = None;
                      alias = None;
                      value_constraint = None;
                    })))
    | None, (Pident _ | Pdot _ | Papply _ | Pextra_ty (_, Pext_ty)) -> None

let representation_arguments types path arguments =
  match find types path with
  | Some data when Option.is_none data.witness ->
      begin match data.gadt with
      | Some metadata when List.length metadata.roles = List.length arguments ->
          Indexed_types.parameters metadata arguments
      | Some _ | None -> arguments
      end
  | Some _ | None -> arguments

(** Compiler aliases of referenced external types share their underlying representation.
*)
let compiler_aliases ?(modules = []) ?(values = []) types
    (structure : Typedtree.structure) =
  let rec persistent = function
    | Path.Pident id -> Ident.persistent id
    | Pdot (parent, _) -> persistent parent
    | Papply _ | Pextra_ty _ -> false
  in
  let collect environment types typ =
    let rec visit (seen, types) typ =
      let id = Types.get_id typ in
      if Set.mem seen id then (seen, types)
      else
        let seen = Set.add seen id in
        let state =
          match Types.get_desc typ with
          | Tconstr (path, _, _) when Option.is_none (find types path) ->
              let normalized = Env.try_normalize_type_path None environment path in
              let native_alias =
                Option.filter normalized ~f:(fun normalized ->
                    (Mutex_primitives.is_type normalized
                    || Condition_primitives.is_type normalized)
                    && not (Path.same path normalized))
              in
              let represented = Option.bind normalized ~f:(find types) in
              let declaration =
                try Some (Env.find_type path environment) with Stdlib.Not_found -> None
              in
              begin match (represented, declaration) with
              | Some represented, _ when persistent path || Option.is_some native_alias ->
                  let types =
                    List.map types ~f:(fun data ->
                        if phys_equal data represented then with_paths data [ path ]
                        else data)
                  in
                  (seen, types)
              | None, Some declaration
                when persistent path
                     && Poly.equal declaration.type_private Public
                     && Option.is_some declaration.type_manifest
                     || Option.is_some native_alias ->
                  let body =
                    match native_alias with
                    | Some path -> Ctype.newconstr path []
                    | None -> Option.value_exn declaration.type_manifest
                  in
                  let alias =
                    {
                      list with
                      paths = [ path ];
                      ctors = [];
                      module_name = Path.name path;
                      parameters = declaration.type_params;
                      alias = Some body;
                      at = declaration.type_loc;
                    }
                  in
                  visit (seen, alias :: types) body
              | Some _, _ | None, (Some _ | None) -> (seen, types)
              end
          | _ -> (seen, types)
        in
        Btype.fold_type_expr visit state typ
    in
    snd (visit (Set.empty (module Int), types) typ)
  in
  let types =
    List.fold modules ~init:types ~f:(fun types (path, environment) ->
        let signature =
          if not (persistent path) then None
          else
            try
              let declaration = Env.find_module path environment in
              match Mtype.scrape environment declaration.md_type with
              | Mty_signature signature -> Some signature
              | Mty_ident _ | Mty_functor _ | Mty_alias _ -> None
            with Stdlib.Not_found -> None
        in
        List.fold (Option.value signature ~default:[]) ~init:types
          ~f:(fun types -> function
          | Types.Sig_type (id, declaration, _, Exported) ->
              collect environment types
                (Ctype.newconstr
                   (Path.Pdot (path, Ident.name id))
                   declaration.type_params)
          | _ -> types))
  in
  let types =
    List.fold values ~init:types ~f:(fun types (environment, typ) ->
        collect environment types typ)
  in
  let types = ref types in
  let default = Tast_iterator.default_iterator in
  let iterator =
    {
      default with
      expr =
        (fun self expression ->
          types := collect expression.Typedtree.exp_env !types expression.exp_type;
          default.expr self expression);
      pat =
        (fun (type k) self (pattern : k Typedtree.general_pattern) ->
          types := collect pattern.pat_env !types pattern.pat_type;
          default.pat self pattern);
      typ =
        (fun self typ ->
          types := collect typ.Typedtree.ctyp_env !types typ.ctyp_type;
          default.typ self typ);
    }
  in
  iterator.structure iterator structure;
  !types

let collection_kind types p = Option.bind (find types p) ~f:(fun d -> d.collection)

let is_collection types p kind =
  match (kind, collection_kind types p) with
  | Sequence, Some Sequence | FinSet, Some FinSet | Set, Some Set | Map, Some Map -> true
  | _ -> false

(** The substitution of [arguments] for [parameters], unless they differ in number. It
    applies abbreviation parameters without linking or modifying compiler types. *)
let substitution parameters arguments =
  match List.zip parameters arguments with
  | Unequal_lengths -> None
  | Ok [] -> Some Fn.id
  | Ok bindings ->
      let rec substitute typ =
        match
          List.find bindings ~f:(fun (parameter, _) ->
              Int.equal (Types.get_id parameter) (Types.get_id typ))
        with
        | Some (_, argument) -> argument
        | None ->
            begin match Types.get_desc typ with
            | Tconstr _ | Ttuple _ | Tarrow _ | Tpoly _ ->
                Btype.newgenty (Compiler_types.map_desc substitute (Types.get_desc typ))
            | _ -> typ
            end
      in
      Some substitute

let instantiate_alias parameters arguments body =
  Option.map (substitution parameters arguments) ~f:(fun substitute -> substitute body)

(** The locally abstract type [id] as an abbreviation of [body], as a GADT match's case
    refines it. *)
let local_alias id body =
  {
    list with
    id = Some id;
    module_name = Ident.name id;
    ctors = [];
    parameters = [];
    alias = Some body;
  }

let alias_body types typ =
  match Types.get_desc typ with
  | Tconstr (path, arguments, _) ->
      Option.bind (find types path) ~f:(fun data ->
          Option.bind data.alias ~f:(instantiate_alias data.parameters arguments))
  | _ -> None

(** Expands transparent abbreviations at the head of a compiler type. *)
let rec expand_aliases (types : t list) (t : Types.type_expr) =
  match alias_body types t with
  | Some body -> expand_aliases types body
  | None ->
      begin match Types.get_desc t with
      | Tpoly (body, []) -> expand_aliases types body
      | _ -> t
      end

(** The name of [path] without the standard library's module prefixes, which tell apart
    paths of the same type: [Stdlib.Seq.node] and [Stdlib__Seq.node]. *)
let standard_name path =
  let name = Path.name path in
  let name = Option.value (String.chop_prefix name ~prefix:"Stdlib.") ~default:name in
  Option.value (String.chop_prefix name ~prefix:"Stdlib__") ~default:name

let same_path p q =
  Path.same p q
  || Ident.global (Path.head p)
     && Ident.global (Path.head q)
     && String.equal (standard_name p) (standard_name q)

(** Whether [a] and [b] are the same type up to the abbreviations of [types]. *)
let rec same_type (types : t list) a b =
  let a = expand_aliases types a and b = expand_aliases types b in
  Types.eq_type a b
  ||
  match (Types.get_desc a, Types.get_desc b) with
  | Tarrow (l, a1, a2, _), Tarrow (m, b1, b2, _) ->
      Poly.equal l m && same_type types a1 b1 && same_type types a2 b2
  | Ttuple xs, Ttuple ys ->
      List.equal
        (fun (l, x) (m, y) -> Option.equal String.equal l m && same_type types x y)
        xs ys
  | Tconstr (p, xs, _), Tconstr (q, ys, _) ->
      same_path p q && List.equal (same_type types) xs ys
  | _ -> false

(** The bindings of [pattern]'s type variables that make it [actual], extending
    [bindings]. *)
let rec match_type (types : t list) bindings pattern actual =
  let pattern = expand_aliases types pattern and actual = expand_aliases types actual in
  match (Types.get_desc pattern, Types.get_desc actual) with
  | (Tvar _ | Tunivar _), _ ->
      begin match List.Assoc.find bindings (Types.get_id pattern) ~equal:Int.equal with
      | Some bound -> Option.some_if (same_type types bound actual) bindings
      | None -> Some ((Types.get_id pattern, actual) :: bindings)
      end
  | Tarrow (l, a1, a2, _), Tarrow (m, b1, b2, _) when Poly.equal l m ->
      Option.bind (match_type types bindings a1 b1) ~f:(fun bindings ->
          match_type types bindings a2 b2)
  | Ttuple xs, Ttuple ys when List.length xs = List.length ys ->
      List.fold2_exn xs ys ~init:(Some bindings) ~f:(fun bindings (_, x) (_, y) ->
          Option.bind bindings ~f:(fun bindings -> match_type types bindings x y))
  | Tconstr (p, xs, _), Tconstr (q, ys, _)
    when same_path p q && List.length xs = List.length ys ->
      List.fold2_exn xs ys ~init:(Some bindings) ~f:(fun bindings x y ->
          Option.bind bindings ~f:(fun bindings -> match_type types bindings x y))
  | _ -> Option.some_if (same_type types pattern actual) bindings

(** The variant representing closure values of the function type [t], if any, applied to
    the types that its family's variables stand for in [t]. *)
let closure_variant (types : t list) (t : Types.type_expr) =
  match Types.get_desc t with
  | Tarrow _ ->
      List.find_map types ~f:(fun data ->
          Option.bind data.closure ~f:(fun closure ->
              Option.bind data.id ~f:(fun id ->
                  Option.bind (match_type types [] closure t) ~f:(fun bindings ->
                      Option.all
                        (List.map (Ctype.free_variables closure) ~f:(fun v ->
                             List.Assoc.find bindings (Types.get_id v) ~equal:Int.equal))
                      |> Option.map ~f:(Ctype.newconstr (Path.Pident id))))))
  | _ -> None

(** Expands transparent abbreviations at the head of a compiler type, and a function type
    of closure values to the variant representing them. *)
let expand (types : t list) (t : Types.type_expr) =
  let t = expand_aliases types t in
  Option.value (closure_variant types t) ~default:t

(** Constructor-set rows retain source constraints despite sharing a runtime carrier. *)
let indexed_instance types typ =
  match Types.get_desc typ with
  | Tconstr (path, arguments, _) ->
      Option.bind (find types path) ~f:(fun data ->
          Option.bind data.gadt ~f:(fun metadata ->
              Option.some_if
                (Option.is_none data.witness
                && List.exists metadata.roles ~f:(function
                  | Constructor_index -> true
                  | _ -> false)
                && List.length arguments = List.length metadata.roles)
                (data, metadata, List.map arguments ~f:(expand types))))
  | _ -> None

let validate_indices types ~at signature =
  let rec visit seen typ =
    let typ = expand types typ in
    let id = Types.get_id typ in
    if Set.mem seen id then Ok seen
    else
      let seen = Set.add seen id in
      let* () =
        match indexed_instance types typ with
        | None -> Ok ()
        | Some (_, metadata, arguments) ->
            List.fold_result (List.zip_exn metadata.roles arguments) ~init:()
              ~f:(fun () (role, argument) ->
                match role with
                | Parameter | Value_index -> Ok ()
                | Constructor_index ->
                    if
                      Result.is_ok
                        (Indexed_types.row_tags ~required:false (expand types argument))
                    then Ok ()
                    else Report.unsupported at "An abstract constructor-set index")
      in
      match Types.get_desc typ with
      | Tconstr (_, args, _) -> List.fold_result args ~init:seen ~f:visit
      | Tarrow (_, input, output, _) ->
          let* seen = visit seen input in
          visit seen output
      | Ttuple fields ->
          List.fold_result fields ~init:seen ~f:(fun seen (_, typ) -> visit seen typ)
      | Tpoly (body, _) -> visit seen body
      | _ -> Ok seen
  in
  let rec rows seen typ =
    let typ = expand types typ in
    let id = Types.get_id typ in
    if Set.mem seen id then (seen, [])
    else
      let seen = Set.add seen id in
      let children children =
        List.fold children ~init:(seen, []) ~f:(fun (seen, found) typ ->
            let seen, more = rows seen typ in
            (seen, more @ found))
      in
      match Types.get_desc typ with
      | Tvariant row -> (seen, [ row ])
      | Tconstr (_, args, _) -> children args
      | Tarrow (_, input, output, _) -> children [ input; output ]
      | Ttuple fields -> children (List.map fields ~f:snd)
      | Tpoly (body, _) -> rows seen body
      | _ -> (seen, [])
  in
  let shared_row left right =
    Types.eq_type (Types.row_more left) (Types.row_more right)
    || List.exists (Types.row_fields left) ~f:(fun (_, left) ->
        match Types.row_field_repr left with
        | Reither _ ->
            List.exists (Types.row_fields right) ~f:(fun (_, right) ->
                match Types.row_field_repr right with
                | Reither _ -> Types.eq_row_field_ext left right
                | Rpresent _ | Rabsent -> false)
        | Rpresent _ | Rabsent -> false)
  in
  let rec split arguments typ =
    match Types.get_desc (expand types typ) with
    | Tarrow (_, argument, result, _) -> split (argument :: arguments) result
    | Tpoly (body, _) -> split arguments body
    | _ -> (arguments, typ)
  in
  let* _ = visit (Set.empty (module Int)) signature in
  let arguments, result = split [] signature in
  let inputs =
    List.concat_map arguments ~f:(fun argument ->
        snd (rows (Set.empty (module Int)) argument))
  in
  let rec check seen typ =
    let typ = expand types typ in
    let id = Types.get_id typ in
    if Set.mem seen id then Ok seen
    else
      let seen = Set.add seen id in
      let* () =
        match indexed_instance types typ with
        | None -> Ok ()
        | Some (_, metadata, arguments) ->
            let arguments = List.map arguments ~f:(expand types) in
            begin match
              ( Indexed_types.allowed ~result:false metadata arguments,
                Indexed_types.allowed ~result:true metadata arguments )
            with
            | Ok upper, Ok lower when not (List.equal String.equal upper lower) ->
                let correlated =
                  List.exists (List.zip_exn metadata.roles arguments)
                    ~f:(fun (role, argument) ->
                      match (role, Types.get_desc argument) with
                      | Constructor_index, Tvariant row ->
                          List.exists inputs ~f:(shared_row row)
                      | _ -> false)
                in
                if correlated then
                  Report.unsupported at
                    "A polymorphic constructor-set index shared by arguments and result"
                else Ok ()
            | Ok _, Ok _ | Error (), _ | _, Error () -> Ok ()
            end
      in
      match Types.get_desc typ with
      | Tconstr (_, args, _) -> List.fold_result args ~init:seen ~f:check
      | Tarrow (_, input, output, _) ->
          let* seen = check seen input in
          check seen output
      | Ttuple fields ->
          List.fold_result fields ~init:seen ~f:(fun seen (_, typ) -> check seen typ)
      | Tpoly (body, _) -> check seen body
      | _ -> Ok seen
  in
  Result.map (check (Set.empty (module Int)) result) ~f:(fun _ -> ())

let validate_callable_indices types ~at ~args ~result =
  let signature =
    List.fold_right args ~init:result ~f:(fun argument result ->
        Btype.newgenty (Tarrow (Nolabel, argument, result, Types.commu_ok)))
  in
  validate_indices types ~at signature

(** Logical zero-argument aliases retain their separate domain metadata. *)
let rec expand_parameterized types t =
  match Types.get_desc t with
  | Tconstr (_, _ :: _, _) ->
      begin match alias_body types t with
      | Some body -> expand_parameterized types body
      | None -> t
      end
  | Tarrow _ -> Option.value (closure_variant types t) ~default:t
  | _ -> t

let desc types t = Types.get_desc (expand types t)

(** Whether [t] is a type of closure values. *)
let is_closure types t =
  match desc types t with
  | Tconstr (path, _, _) ->
      List.exists types ~f:(fun data ->
          Option.is_some data.closure
          && Option.exists data.id ~f:(fun id -> Path.same path (Path.Pident id)))
  | _ -> false

(** Express native locally abstract types through their quantified variables. *)
let quantified_type types typ =
  let rec project typ =
    let copy desc = Ctype.newty (Compiler_types.map_desc project desc) in
    match Types.get_desc typ with
    | Tvar _ | Tunivar _ -> typ
    | Tconstr (path, [], _) as desc ->
        begin match Option.bind (find types path) ~f:(fun data -> data.variable) with
        | Some variable -> variable
        | None -> copy desc
        end
    | desc -> copy desc
  in
  project typ

(** Trusted abstract views retain their carriers across compiler alias expansion. *)
let is_opaque types typ =
  match desc types typ with
  | Tconstr (path, _, _) ->
      Option.exists (find types path) ~f:(fun data -> Option.is_some data.library)
  | _ -> false

let instantiate (data : t) arguments =
  Option.map (substitution data.parameters arguments) ~f:(fun substitute ->
      {
        data with
        ctors =
          List.map data.ctors ~f:(fun ctor ->
              {
                ctor with
                args = List.map ctor.args ~f:substitute;
                inline_record =
                  Option.map ctor.inline_record ~f:(fun record ->
                      {
                        record_parameters =
                          List.map record.record_parameters ~f:substitute;
                        record_fields =
                          List.map record.record_fields ~f:(fun field ->
                              { field with typ = substitute field.typ });
                      });
              });
        heap =
          Option.map data.heap
            ~f:(List.map ~f:(fun field -> { field with typ = substitute field.typ }));
      })

let is_value_family (data : t) =
  (not (List.is_empty data.parameters))
  && Option.is_none data.family && Option.is_none data.alias && Option.is_none data.heap
  && Option.is_none data.atomic_procedure

let value_family_name (data : t) =
  String.concat ~sep:"." (Option.value data.module_path ~default:[ data.module_name ])
  ^ "$Values"

let value_family types typ =
  match desc types typ with
  | Tconstr (path, arguments, _) ->
      Option.bind (find types path) ~f:(fun data ->
          Option.some_if
            (is_value_family data && List.length arguments = List.length data.parameters)
            (data, representation_arguments types path arguments))
  | _ -> None

(** Variable IDs are local to the typed binding and never become generated names. *)
let find_variable (types : t list) variable =
  let variable = expand types variable in
  match Types.get_desc variable with
  | Tvar _ | Tunivar _ ->
      List.find types ~f:(fun data ->
          Option.exists data.variable ~f:(fun bound ->
              Int.equal (Types.get_id (expand types bound)) (Types.get_id variable)))
  | _ -> None

(** The environment type of the callback type [typ]: the one bound to this very type, or
    else the one environment type bound to equal types, as a copy of a signature has. *)
let find_callback (types : t list) typ =
  let original = typ in
  let typ = expand_aliases types typ in
  match Types.get_desc typ with
  | Tarrow _ -> begin
      let callbacks = List.filter types ~f:(fun data -> Option.is_some data.callback) in
      let bound_to equal =
        List.filter callbacks ~f:(fun data ->
            Option.exists data.callback ~f:(fun bound ->
                equal (expand_aliases types bound)))
      in
      (* An abbreviation expands to a fresh type each time, so its own node identifies it. *)
      let same_node =
        List.filter callbacks ~f:(fun data ->
            Option.exists data.callback ~f:(fun bound ->
                Int.equal (Types.get_id bound) (Types.get_id original)))
      in
      match
        same_node
        @ bound_to (fun bound -> Int.equal (Types.get_id bound) (Types.get_id typ))
      with
      | data :: _ -> Some data
      | [] ->
          begin match
            bound_to (fun bound -> Ctype.is_equal Env.empty false [ bound ] [ typ ])
          with
          | data :: rest
            when List.for_all rest ~f:(fun other ->
                     Option.equal Poly.equal other.backend_type data.backend_type) ->
              Some data
          | _ -> None
          end
    end
  | _ -> None

(** The [ocaml] of the constructor [cstr] of [d]: its name, or for an exception, the key
    of its declaration. *)
let constructor_key (d : t) (cstr : Data_types.constructor_description) =
  match cstr.cstr_tag with
  | Cstr_extension (path, _) ->
      let name = Path.name path in
      let name =
        Option.value
          (List.Assoc.find d.extension_aliases path ~equal:Path.same)
          ~default:name
      in
      if List.exists d.extension_keys ~f:(fun (_, key) -> String.equal key name) then name
      else
        begin match
          List.Assoc.find d.extension_keys cstr.cstr_uid ~equal:Shape.Uid.equal
        with
        | Some key -> key
        | None -> cstr.cstr_name
        end
  | _ -> cstr.cstr_name

(** The backend constructor of [cstr], retaining its source payload types. *)
let find_cstr (types : t list) (cstr : Data_types.constructor_description) =
  match Types.get_desc cstr.cstr_res with
  | Tconstr (p, _, _) ->
      Option.bind (find types p) ~f:(fun d ->
          let key = constructor_key d cstr in
          Option.map
            (List.find d.ctors ~f:(fun c -> String.equal c.ocaml key))
            ~f:(fun c ->
              let args = if Option.is_some d.id then cstr.cstr_args else c.args in
              (d, { c with args })))
  | _ -> None

(** Whether [p] is the path of [Stdlib.ref]. *)
let is_ref (p : Path.t) =
  match p with
  | Pdot (Pident m, "ref") -> String.equal (Ident.name m) "Stdlib"
  | _ -> false

(** Whether [p] is the path of [Stdlib.Atomic.t]. *)
let is_atomic (p : Path.t) =
  match Path.name p with "Stdlib.Atomic.t" | "Stdlib__Atomic.t" -> true | _ -> false

(** The standard library's opaque domain handles. *)
let is_domain (p : Path.t) =
  match p with
  | Pdot (Pdot (Pident root, "Domain"), "t") ->
      Ident.persistent root && String.equal (Ident.name root) "Stdlib"
  | Pdot (Pident root, "t") ->
      Ident.persistent root && String.equal (Ident.name root) "Stdlib__Domain"
  | Pident _ | Pdot _ | Papply _ | Pextra_ty _ -> false

(** Native mutex handles have no payload type parameter. *)
let is_mutex = Mutex_primitives.is_type

let is_condition = Condition_primitives.is_type

(** Whether [p] is the path of OCaml's [array]. *)
let is_array (p : Path.t) = Path.same p Predef.path_array

let is_reference p =
  is_ref p || is_atomic p || is_array p || is_domain p || is_mutex p || is_condition p

let is_reference_type path arguments =
  if is_mutex path || is_condition path then List.is_empty arguments
  else is_reference path && List.length arguments = 1

(** The opaque reference type used for proof-only storage. *)
let is_ghost (p : Path.t) = String.equal (Path.name p) "Ghost.t"

(** The proof-only one-shot prophecy handle. *)
let is_prophecy (p : Path.t) = String.equal (Path.name p) "Ghost.Prophecy.t"

(** The fractional permission type of specifications. *)
let is_permission (p : Path.t) = String.equal (Path.name p) "Permission.t"

(** Whether [t] itself is a heap reference, rather than a value containing one. *)
let is_heap_ref (types : t list) (t : Types.type_expr) =
  match desc types t with
  | Tconstr (p, arguments, _) when is_reference_type p arguments -> true
  | Tconstr (p, [], _) when is_ghost p -> true
  | Tconstr (p, _, _) -> Option.exists (find types p) ~f:(fun d -> Option.is_some d.heap)
  | _ -> false

(** Owners of generic data layouts retained in a value's Raven type. *)
let cell_namespaces (data : t list) (typ : Types.type_expr) =
  let rec collect typ =
    match desc data typ with
    | Tconstr (path, arguments, _) when is_reference_type path arguments -> []
    | Tconstr (path, [ element ], _)
      when Path.same path Predef.path_list || Path.same path Predef.path_option ->
        collect element
    | Tconstr (path, arguments, _) when Option.is_some (collection_kind data path) ->
        List.concat_map arguments ~f:collect
    | Tconstr (path, arguments, _) when Option.exists (find data path) ~f:is_value_family
      ->
        List.concat_map arguments ~f:collect
    | Tconstr (path, [], _) ->
        begin match find data path with
        | Some { heap = None; cell_namespace = Some owner; _ } -> [ owner ]
        | Some _ | None -> []
        end
    | Ttuple components ->
        List.concat_map components ~f:(fun (_, element) -> collect element)
    | _ -> []
  in
  List.fold (collect typ) ~init:[] ~f:(fun owners owner ->
      if List.mem owners owner ~equal:(List.equal String.equal) then owners
      else owners @ [ owner ])

(** The data type and constructor named [ocaml] in a contract: the latest such
    constructor, as in OCaml, where those of lists and options come first. *)
let find_ctor (types : t list) (ocaml : string) =
  List.find_map
    (List.rev (list :: option :: types))
    ~f:(fun d ->
      Option.map
        (List.find d.ctors ~f:(fun c -> String.equal c.ocaml ocaml))
        ~f:(fun c -> (d, c)))

let ctor_name ~loc:l (d : t) (c : ctor) =
  R.Name.make ~loc:l ~path:(Option.value d.module_path ~default:[ d.module_name ]) c.raven

let rec is_int types t =
  let t = expand_parameterized types t in
  match Types.get_desc t with
  | Tconstr (p, [], _) ->
      begin match find types p with
      | Some { mathematical_integer = true; _ } | Some { mathematical = true; _ } -> false
      | Some { alias = Some t; _ } -> is_int types t
      | _ -> Path.same p Predef.path_int
      end
  | Tpoly (t, []) -> is_int types t
  | _ -> false

let rec abstract_value_constraint types t =
  let t = expand_parameterized types t in
  match Types.get_desc t with
  | Tconstr (path, arguments, _) when not (List.is_empty arguments) ->
      Option.bind (find types path) ~f:(fun data ->
          if
            Option.is_none data.library
            && List.equal Types.eq_type data.parameters arguments
          then data.value_constraint
          else None)
  | Tvar _ | Tunivar _ ->
      Option.bind (find_variable types t) ~f:(fun data -> data.value_constraint)
  | Tconstr (path, [], _) ->
      begin match find types path with
      | Some { mathematical = true; _ } -> None
      | Some { value_constraint = Some constraint_; _ } -> Some constraint_
      | Some { alias = Some body; _ } -> abstract_value_constraint types body
      | Some _ | None -> None
      end
  | Tpoly (body, []) -> abstract_value_constraint types body
  | _ -> None

(** Whether the carrier contains values outside the source value domain. Recursive
    algebraic cycles without constrained payloads have a trivial domain. *)
let has_domain types t =
  let rec visit seen t =
    let t = expand_parameterized types t in
    let mathematical =
      match Types.get_desc t with
      | Tconstr (path, _, _) ->
          Option.exists (find types path) ~f:(fun d -> d.mathematical)
      | _ -> false
    in
    if mathematical then false
    else if
      Option.is_some (value_family types t)
      || (match Types.get_desc t with
        | Tconstr (path, _, _) ->
            Option.exists (find types path) ~f:(fun data -> Option.is_some data.family)
        | _ -> false)
      || Option.is_some (abstract_value_constraint types t)
      || is_int types t
    then true
    else
      match Types.get_desc t with
      | Tconstr (path, [], _) ->
          begin match find types path with
          | Some { mathematical_integer = true; _ } -> false
          | Some { alias = Some body; _ } -> visit seen body
          | Some { heap = Some _; _ } | Some { library = Some _; _ } -> false
          | Some data when data.empty -> true
          | Some data when not (List.mem seen path ~equal:Path.same) ->
              List.exists data.ctors ~f:(fun ctor ->
                  List.exists ctor.args ~f:(visit (path :: seen)))
          | Some _ | None -> false
          end
      | Tconstr (path, [ element ], _)
        when Path.same path Predef.path_list || Path.same path Predef.path_option ->
          visit seen element
      | Ttuple components -> List.exists components ~f:(fun (_, t) -> visit seen t)
      | Tpoly (body, []) -> visit seen body
      | _ -> false
  in
  visit [] t

(** Storage identities use the translated type structure, rather than a display tag.
    References have one representation; nominal value types retain their owner. *)
type type_key =
  | Int_key
  | Integer_key
  | Bool_key
  | Unit_key
  | Ref_key
  | Permission_key
  | Named_key of string list
  | Applied_key of string list * type_key list
  | List_key of type_key
  | Option_key of type_key
  | Seq_key of type_key
  | Finset_key of type_key
  | Set_key of type_key
  | Map_key of type_key * type_key
  | Tuple_key of type_key list
  | Atomic_token_key of string list

let equal_type_key = Poly.equal

let rec type_key types t =
  let t = expand_parameterized types t in
  let mathematical =
    match Types.get_desc t with
    | Tconstr (path, [], _) ->
        Option.exists (find types path) ~f:(fun data -> data.mathematical_integer)
    | _ -> false
  in
  let unary constructor element = Option.map (type_key types element) ~f:constructor in
  let alias =
    match Types.get_desc t with
    | Tconstr (path, [], _) -> Option.bind (find types path) ~f:(fun data -> data.alias)
    | Tpoly (body, []) -> Some body
    | _ -> None
  in
  if mathematical then Some Integer_key
  else if Option.is_some alias then type_key types (Option.value_exn alias)
  else
    match desc types t with
    | Tvar _ | Tunivar _ ->
        Option.map
          (Option.bind (find_variable types t) ~f:(fun data -> data.backend_type))
          ~f:(fun backend -> Named_key (backend.Qualified_name.path @ [ backend.name ]))
    | Tconstr (p, [], _) when Path.same p Predef.path_int -> Some Int_key
    | Tconstr (p, [], _) when Path.same p Predef.path_bool -> Some Bool_key
    | Tconstr (p, [], _) when Path.same p Predef.path_unit -> Some Unit_key
    | Tconstr (p, [], _) when is_permission p -> Some Permission_key
    | Tconstr (p, [], _) when is_ghost p -> Some Ref_key
    | Tconstr (p, [ element ], _) when is_prophecy p ->
        unary (fun key -> Applied_key ([ "Ghost"; "Prophecy" ], [ key ])) element
    | Tconstr (p, arguments, _) when is_reference_type p arguments -> Some Ref_key
    | Tconstr (p, [ element ], _) when Path.same p Predef.path_list ->
        unary (fun key -> List_key key) element
    | Tconstr (p, [ element ], _) when Path.same p Predef.path_option ->
        unary (fun key -> Option_key key) element
    | Tconstr (p, arguments, _) when Option.is_some (collection_kind types p) ->
        begin match (collection_kind types p, arguments) with
        | Some Sequence, [ element ] -> unary (fun key -> Seq_key key) element
        | Some FinSet, [ element ] -> unary (fun key -> Finset_key key) element
        | Some Set, [ element ] -> unary (fun key -> Set_key key) element
        | Some Map, [ key; value ] ->
            Option.map
              (Option.both (type_key types key) (type_key types value))
              ~f:(fun (key, value) -> Map_key (key, value))
        | _ -> None
        end
    | Tconstr (path, _, _)
      when Option.exists (find types path) ~f:(fun data -> Option.is_some data.heap) ->
        Some Ref_key
    | Tconstr (path, arguments, _)
      when Option.exists (find types path) ~f:(fun data -> Option.is_some data.family) ->
        let data = Option.value_exn (find types path) in
        let family = Option.value_exn data.family in
        Option.bind (project_family_arguments family arguments) ~f:(fun arguments ->
            Option.map
              (Option.all (List.map arguments ~f:(dictionary_type_key types)))
              ~f:(fun arguments ->
                Applied_key
                  ( String.split family.worker ~on:'.' @ String.split family.member ~on:'.',
                    arguments )))
    | Tconstr (p, arguments, _) when Option.exists (find types p) ~f:is_value_family ->
        let data = Option.value_exn (find types p) in
        Option.map
          (Option.all
             (List.map (representation_arguments types p arguments) ~f:(type_key types)))
          ~f:(fun arguments ->
            Applied_key
              (Option.value data.module_path ~default:[ data.module_name ], arguments))
    | Tconstr (path, _, _)
      when Option.exists (find types path) ~f:(fun data ->
               Option.is_some data.atomic_procedure) ->
        Option.bind (find types path) ~f:(fun data ->
            Option.map data.atomic_procedure ~f:(fun operation ->
                Atomic_token_key (String.split operation ~on:'.')))
    | Tconstr (p, [], _) ->
        Option.map (find types p) ~f:(fun data ->
            match (data.heap, data.atomic_procedure, data.backend_type) with
            | Some _, _, _ -> Ref_key
            | None, Some operation, _ -> Atomic_token_key (String.split operation ~on:'.')
            | None, None, Some qualified ->
                Named_key (qualified.Qualified_name.path @ [ qualified.name ])
            | None, None, None -> Named_key [ data.module_name; "T" ])
    | Ttuple components ->
        Option.map
          (Option.all (List.map components ~f:(fun (_, t) -> type_key types t)))
          ~f:(fun keys -> Tuple_key keys)
    | Tpoly (body, []) -> type_key types body
    | _ -> None

(* A family index retains its value dictionary identity, including its domain. *)
and dictionary_type_key types t =
  let ( let* ) value f = Option.bind value ~f in
  match desc types t with
  | Tconstr (path, arguments, _)
    when Option.exists (find types path) ~f:(fun data -> Option.is_some data.family) ->
      let family = Option.value_exn (Option.value_exn (find types path)).family in
      let* arguments = project_family_arguments family arguments in
      let* arguments = Option.all (List.map arguments ~f:(dictionary_type_key types)) in
      Some
        (Applied_key
           ( ("dictionary" :: String.split family.worker ~on:'.')
             @ String.split family.dictionary ~on:'.',
             arguments ))
  | _ ->
      begin match indexed_instance types (expand types t) with
      | Some (data, metadata, arguments) ->
          let* carrier = type_key types t in
          let allowed =
            Option.value
              (Result.ok (Indexed_types.allowed ~result:false metadata arguments))
              ~default:(List.map data.ctors ~f:(fun ctor -> ctor.raven))
          in
          let* payloads =
            Option.all
              (List.map
                 (Indexed_types.parameters metadata arguments)
                 ~f:(dictionary_type_key types))
          in
          Some
            (Tuple_key
               [
                 carrier; Applied_key ([ "indexed"; data.module_name ] @ allowed, payloads);
               ])
      | None ->
          begin match abstract_value_constraint types t with
          | Some { Qualified_name.path; name = "holds" } when not (List.is_empty path) ->
              Some (Named_key ("dictionary" :: path))
          | constraint_ ->
              let* carrier = type_key types t in
              let* domain =
                match constraint_ with
                | Some predicate ->
                    Some (Named_key (("domain" :: predicate.path) @ [ predicate.name ]))
                | None when is_int types t -> Some (Named_key [ "bounded_int" ])
                | None when not (has_domain types t) ->
                    Some (Named_key [ "unrestricted" ])
                | None ->
                    begin match desc types t with
                    | Tconstr (path, [ element ], _) when Path.same path Predef.path_list
                      ->
                        Option.map (dictionary_type_key types element) ~f:(fun key ->
                            List_key key)
                    | Tconstr (path, [ element ], _)
                      when Path.same path Predef.path_option ->
                        Option.map (dictionary_type_key types element) ~f:(fun key ->
                            Option_key key)
                    | Tconstr (path, arguments, _)
                      when Option.exists (find types path) ~f:is_value_family ->
                        let data = Option.value_exn (find types path) in
                        Option.map
                          (Option.all
                             (List.map
                                (representation_arguments types path arguments)
                                ~f:(dictionary_type_key types)))
                          ~f:(fun arguments ->
                            Applied_key
                              (String.split (value_family_name data) ~on:'.', arguments))
                    | Ttuple components ->
                        Option.map
                          (Option.all
                             (List.map components ~f:(fun (_, element) ->
                                  dictionary_type_key types element)))
                          ~f:(fun keys -> Tuple_key keys)
                    | _ -> Some (Named_key [ "nominal" ])
                    end
              in
              Some (Tuple_key [ carrier; domain ])
          end
      end

let rec key_name = function
  | Int_key -> "Int"
  | Integer_key -> "Integer"
  | Bool_key -> "Bool"
  | Unit_key -> "Unit"
  | Ref_key -> "Ref"
  | Permission_key -> "Permission"
  | Named_key path -> "Named$" ^ framed path
  | Applied_key (path, arguments) ->
      "Applied$" ^ framed [ framed path; framed (List.map arguments ~f:key_name) ]
  | List_key child -> key_name child ^ "List"
  | Option_key child -> key_name child ^ "Option"
  | Seq_key child -> key_name child ^ "Seq"
  | Finset_key child -> key_name child ^ "FinSet"
  | Set_key child -> key_name child ^ "Set"
  | Map_key (key, value) -> "Map$" ^ framed [ key_name key; key_name value ]
  | Tuple_key arguments -> "Tuple$" ^ framed (List.map arguments ~f:key_name)
  | Atomic_token_key path -> "Token$" ^ framed [ key_name (Named_key path) ]

(** A short, readable rendering of [key] for generated names; not injective. *)
let rec readable_key = function
  | Int_key -> "Int"
  | Integer_key -> "Integer"
  | Bool_key -> "Bool"
  | Unit_key -> "Unit"
  | Ref_key -> "Ref"
  | Permission_key -> "Permission"
  | Named_key path -> readable_path path
  | Applied_key (path, arguments) ->
      readable_path path ^ String.concat (List.map arguments ~f:readable_key)
  | List_key child -> readable_key child ^ "List"
  | Option_key child -> readable_key child ^ "Option"
  | Seq_key child -> readable_key child ^ "Seq"
  | Finset_key child -> readable_key child ^ "FinSet"
  | Set_key child -> readable_key child ^ "Set"
  | Map_key (key, value) -> "Map" ^ readable_key key ^ readable_key value
  | Tuple_key arguments -> "Tuple" ^ String.concat (List.map arguments ~f:readable_key)
  | Atomic_token_key path -> readable_path path ^ "Token"

(** The last informative component of [path]: a module's rather than its [Carrier] or [T].
*)
and readable_path path =
  match List.rev path with
  | ("Carrier" | "T" | "t") :: owner :: _ -> owner
  | last :: _ -> last
  | [] -> "Value"

let relative_path owner path =
  let rec strip owner path =
    match (owner, path) with
    | [], rest -> Some rest
    | prefix :: owner, component :: path when String.equal prefix component ->
        strip owner path
    | _ -> None
  in
  Option.value (strip owner path) ~default:path

let rec relative_key owner = function
  | (Int_key | Integer_key | Bool_key | Unit_key | Ref_key | Permission_key) as key -> key
  | Named_key path -> Named_key (relative_path owner path)
  | Applied_key (path, arguments) ->
      Applied_key (relative_path owner path, List.map arguments ~f:(relative_key owner))
  | List_key child -> List_key (relative_key owner child)
  | Option_key child -> Option_key (relative_key owner child)
  | Seq_key child -> Seq_key (relative_key owner child)
  | Finset_key child -> Finset_key (relative_key owner child)
  | Set_key child -> Set_key (relative_key owner child)
  | Map_key (key, value) -> Map_key (relative_key owner key, relative_key owner value)
  | Tuple_key arguments -> Tuple_key (List.map arguments ~f:(relative_key owner))
  | Atomic_token_key path -> Atomic_token_key (relative_path owner path)

type cell_key = {
  namespace : string list;
  prefix : string;
  suffix : string;
  payload : type_key;
}

let equal_cell_key = Poly.equal

let cell_identity ~prefix ~suffix data typ =
  let namespace =
    match cell_namespaces data typ with
    | [] -> Some []
    | [ owner ] -> Some owner
    | owners when List.for_all owners ~f:(fun owner -> List.length owner = 1) -> Some []
    | _ -> None
  in
  Option.bind namespace ~f:(fun namespace ->
      Option.map (type_key data typ) ~f:(fun payload ->
          { namespace; prefix; suffix; payload = relative_key namespace payload }))

let cell_key_name key =
  String.concat ~sep:"."
    (key.namespace @ [ key.prefix ^ key_name key.payload ^ key.suffix ])

(** A structural tag for attaching ghost fields to source allocations. *)
let allocation_tag ~prefix ~suffix data typ =
  Option.map (cell_identity ~prefix ~suffix data typ) ~f:cell_key_name

(** A container domain must be declared where all of its carrier parameters are visible.
    Layout-dependent carriers retain the layout's own domain members. *)
let domain_identity types t =
  let rec scopes seen t =
    let t = expand_parameterized types t in
    match Types.get_desc t with
    | Tvar _ | Tunivar _ ->
        Option.value_map (find_variable types t) ~default:[] ~f:(fun data ->
            Option.to_list data.domain_scope)
    | Tconstr (path, arguments, _) when is_reference_type path arguments -> []
    | Tconstr (path, arguments, _)
      when Option.exists (find types path) ~f:(fun data -> Option.is_some data.family) ->
        let family = Option.value_exn (Option.value_exn (find types path)).family in
        let arguments =
          Option.value (project_family_arguments family arguments) ~default:arguments
        in
        family.scope :: List.concat_map arguments ~f:(scopes seen)
    | Tconstr (path, arguments, _) when Option.exists (find types path) ~f:is_value_family
      ->
        Option.to_list (Option.bind (find types path) ~f:(fun data -> data.domain_scope))
        @ List.concat_map (representation_arguments types path arguments) ~f:(scopes seen)
    | Tconstr (path, [], _) ->
        begin match find types path with
        | Some { heap = Some _; _ } -> []
        | Some data ->
            let own = Option.to_list data.domain_scope in
            begin match data.alias with
            | Some body ->
                (if Option.is_some data.value_constraint then own else [])
                @ scopes seen body
            | None when data.mathematical -> own
            | None when not (List.mem seen path ~equal:Path.same) ->
                own
                @ List.concat_map data.ctors ~f:(fun ctor ->
                    List.concat_map ctor.args ~f:(scopes (path :: seen)))
            | None -> own
            end
        | None -> []
        end
    | Tconstr (path, [ element ], _)
      when Path.same path Predef.path_list || Path.same path Predef.path_option ->
        scopes seen element
    | Ttuple components -> List.concat_map components ~f:(fun (_, t) -> scopes seen t)
    | Tpoly (body, []) -> scopes seen body
    | _ -> []
  in
  let prefix outer inner = List.is_prefix inner ~prefix:outer ~equal:String.equal in
  let merge scope next =
    if prefix scope next then Some next
    else if prefix next scope then Some scope
    else None
  in
  Option.bind (cell_identity ~prefix:"ocaml_value$" ~suffix:"" types t) ~f:(fun key ->
      if not (List.is_empty key.namespace) then Some key
      else
        Option.map
          (List.fold (scopes [] t) ~init:(Some []) ~f:(fun scope next ->
               Option.bind scope ~f:(fun scope -> merge scope next)))
          ~f:(fun namespace ->
            { key with namespace; payload = relative_key namespace key.payload }))

let container types t =
  Option.is_some (value_family types t)
  || (match desc types t with
    | Tconstr (path, _, _) ->
        Option.exists (find types path) ~f:(fun data -> Option.is_some data.family)
    | _ -> false)
  ||
  match desc types t with
  | Tconstr (path, [ _ ], _)
    when Path.same path Predef.path_list || Path.same path Predef.path_option ->
      true
  | Ttuple _ -> true
  | _ -> false

let structural_constraint_name types t =
  match domain_identity types t with
  | Some key -> Some (cell_key_name key)
  | None -> Option.map (type_key types t) ~f:(fun key -> "ocaml_value$" ^ key_name key)

let rec domain_key ~namespace types t =
  match abstract_value_constraint types t with
  | Some predicate ->
      let parts = predicate.Qualified_name.path @ [ predicate.name ] in
      let parts =
        if List.is_prefix parts ~prefix:namespace ~equal:String.equal then
          List.drop parts (List.length namespace)
        else parts
      in
      "abstract$" ^ framed parts
  | None when is_int types t -> "bounded_int"
  | None when not (has_domain types t) -> "unrestricted"
  | None -> (
      match indexed_instance types (expand types t) with
      | Some (data, metadata, arguments) ->
          let allowed =
            Option.value
              (Result.ok (Indexed_types.allowed ~result:false metadata arguments))
              ~default:(List.map data.ctors ~f:(fun ctor -> ctor.raven))
          in
          "indexed$"
          ^ framed
              (data.module_name :: framed allowed
              :: List.map
                   (Indexed_types.parameters metadata arguments)
                   ~f:(domain_key ~namespace types))
      | None -> (
          match desc types t with
          | Tconstr (path, [ element ], _) when Path.same path Predef.path_list ->
              "list$" ^ framed [ domain_key ~namespace types element ]
          | Tconstr (path, [ element ], _) when Path.same path Predef.path_option ->
              "option$" ^ framed [ domain_key ~namespace types element ]
          | Tconstr (path, arguments, _)
            when Option.exists (find types path) ~f:is_value_family ->
              let data = Option.value_exn (find types path) in
              "family$"
              ^ framed
                  (framed (String.split (value_family_name data) ~on:'.')
                  :: List.map (representation_arguments types path arguments)
                       ~f:(fun argument ->
                         Option.value_map (dictionary_name types argument)
                           ~default:"unsupported" ~f:(fun dictionary ->
                             framed
                               (relative_path namespace (String.split dictionary ~on:'.'))))
                  )
          | Ttuple components ->
              "tuple$"
              ^ framed
                  (List.map components ~f:(fun (_, t) -> domain_key ~namespace types t))
          | _ ->
              "nominal$"
              ^ framed
                  (Option.value_map (structural_constraint_name types t) ~default:[]
                     ~f:(fun name ->
                       let parts = String.split name ~on:'.' in
                       if List.is_prefix parts ~prefix:namespace ~equal:String.equal then
                         List.drop parts (List.length namespace)
                       else parts))))

and dictionary_name types t =
  match desc types t with
  | Tconstr (path, _, _)
    when Option.exists (find types path) ~f:(fun data -> Option.is_some data.family) ->
      supplied_dictionary types t
  | _ -> (
      match supplied_dictionary types t with
      | Some dictionary -> Some dictionary
      | None when is_int types t -> Some Prelude.value_int
      | None ->
          Option.map (domain_identity types t) ~f:(fun key ->
              let structural =
                framed
                  [ key_name key.payload; domain_key ~namespace:key.namespace types t ]
              in
              let dictionary =
                String.concat ~sep:"."
                  (key.namespace
                  @ [
                      Fresh_names.for_key ~key:("Values$" ^ structural)
                        ("Values$" ^ readable_key key.payload);
                    ])
              in
              match value_family types t with
              | Some (data, _)
                when Option.is_none data.library && (not data.mathematical)
                     && Option.is_none (indexed_instance types (expand types t)) ->
                  dictionary ^ ".Self"
              | _ -> dictionary))

and supplied_dictionary types t =
  match desc types t with
  | Tconstr (path, arguments, _)
    when Option.exists (find types path) ~f:(fun data -> Option.is_some data.family) ->
      let data = Option.value_exn (find types path) in
      let family = Option.value_exn data.family in
      Option.map (family_instance types data arguments) ~f:(fun instance ->
          instance.family_name ^ "." ^ family.dictionary)
  | _ ->
      begin match abstract_value_constraint types t with
      | Some { Qualified_name.path; name = "holds" } ->
          Option.some_if (not (List.is_empty path)) (String.concat ~sep:"." path)
      | Some _ | None -> None
      end

and family_instance types (data : t) arguments =
  let ( let* ) value f = Option.bind value ~f in
  let* family = data.family in
  let* _ = Option.some_if (List.length arguments = List.length data.parameters) () in
  let* arguments = project_family_arguments family arguments in
  let* family_arguments = Option.all (List.map arguments ~f:(dictionary_name types)) in
  let scopes =
    family.scope
    :: List.map arguments ~f:(fun argument ->
        Option.value_map (domain_identity types argument) ~default:[] ~f:(fun key ->
            key.namespace))
  in
  let* family_namespace =
    List.fold scopes ~init:(Some []) ~f:(fun scope next ->
        let* scope = scope in
        if List.is_prefix next ~prefix:scope ~equal:String.equal then Some next
        else if List.is_prefix scope ~prefix:next ~equal:String.equal then Some scope
        else None)
  in
  let self_arguments =
    List.mapi arguments ~f:(fun index _ -> family.worker ^ ".A" ^ Int.to_string index)
  in
  let family_name =
    if List.equal String.equal family_arguments self_arguments then family.worker
    else
      (* Arguments are named relative to the instance's namespace, so that identical
         instances in different namespaces share a name. *)
      let relative name =
        let path = List.filter (String.split name ~on:'.') ~f:(Fn.non String.is_empty) in
        relative_path family_namespace path
      in
      let path_key name = framed (relative name) in
      let readable name =
        match List.rev (relative name) with
        | "Family" :: owner :: _ -> owner
        | _ ->
            let leaf = readable_path (relative name) in
            Option.value (String.chop_suffix leaf ~suffix:"$Family") ~default:leaf
      in
      String.concat ~sep:"."
        (family_namespace
        @ [
            Fresh_names.for_key
              ~key:
                ("Family$"
                ^ framed (List.map (family.worker :: family_arguments) ~f:path_key))
              ("Family$"
              ^ String.concat ~sep:"$"
                  (List.map (family.worker :: family_arguments) ~f:readable));
          ])
  in
  Some { family_namespace; family_worker = family.worker; family_arguments; family_name }

let constraint_name types t =
  match abstract_value_constraint types t with
  | Some constraint_ -> Some (Qualified_name.to_string constraint_)
  | None when is_int types t -> Some Prelude.in_range
  | None when not (has_domain types t) -> None
  | None when container types t ->
      Option.map (dictionary_name types t) ~f:(fun dictionary -> dictionary ^ ".holds")
  | None -> structural_constraint_name types t

let domain_namespace types t =
  Option.map (domain_identity types t) ~f:(fun key -> key.namespace)

(** The Raven type of the OCaml type [t]; [self] is the data type being defined, if any,
    which its module calls [T]. *)
let rec typ (types : t list) ?self ~(at : Location.t) (t : Types.type_expr) :
    (R.Type.t, Report.error) Result.t =
  let l = loc at in
  let types = Option.value_map self ~default:types ~f:(fun self -> self :: types) in
  match desc types t with
  | Tvar _ | Tunivar _ ->
      begin match
        Option.bind (find_variable types t) ~f:(fun data -> data.backend_type)
      with
      | Some backend -> Ok (R.Type.named ~loc:l (Qualified_name.raven ~loc:l backend) [])
      | None -> Report.unsupported at "An unbound polymorphic type variable"
      end
  | Tconstr (p, [], _) when Path.same p Predef.path_int -> Ok (R.Type.int ~loc:l)
  | Tconstr (p, [], _) when Path.same p Predef.path_bool -> Ok (R.Type.bool ~loc:l)
  | Tconstr (p, [], _) when Path.same p Predef.path_unit -> Ok (R.Type.tuple ~loc:l [])
  | Tconstr (p, [], _) when Path.same p Predef.path_float ->
      Ok (R.Type.named ~loc:l (R.Name.make ~loc:l Prelude.float_type) [])
  | Tconstr (p, [], _) when is_ghost p -> Ok (R.Type.ref ~loc:l)
  | Tconstr (p, [ element ], _) when is_prophecy p ->
      let* element = typ types ?self ~at element in
      Ok (R.Prophecy.type_ ~loc:l element)
  | Tconstr (p, [], _) when is_permission p -> Ok (R.Type.real ~loc:l)
  | Tconstr (p, [ elt ], _)
    when Path.same p Predef.path_list || Path.same p Predef.path_option ->
      let* elt = typ types ?self ~at elt in
      let d = Option.value_exn (find types p) in
      Ok (R.Type.named ~loc:l (R.Name.make ~loc:l d.module_name) [ elt ])
  | Tconstr (p, arguments, _) when is_reference_type p arguments -> Ok (R.Type.ref ~loc:l)
  | Tconstr (p, [ elt ], _) when Option.exists (find types p) ~f:is_sequence ->
      let* elt = typ types ?self ~at elt in
      Ok (R.Type.named ~loc:l (R.Name.make ~loc:l "Seq") [ elt ])
  | Tconstr (p, [ elt ], _) when is_collection types p FinSet ->
      let* elt = typ types ?self ~at elt in
      Ok (R.Type.fin_set ~loc:l elt)
  | Tconstr (p, [ elt ], _) when is_collection types p Set ->
      let* elt = typ types ?self ~at elt in
      Ok (R.Type.set ~loc:l elt)
  | Tconstr (p, [ key; value ], _) when is_collection types p Map ->
      let* key = typ types ?self ~at key in
      let* value = typ types ?self ~at value in
      Ok (R.Type.map ~loc:l key value)
  | Tconstr (path, _, _)
    when Option.exists (find types path) ~f:(fun data -> Option.is_some data.heap) ->
      Ok (R.Type.ref ~loc:l)
  | Tconstr (path, arguments, _)
    when Option.exists (find types path) ~f:(fun data -> Option.is_some data.family) ->
      let data = Option.value_exn (find types path) in
      let family = Option.value_exn data.family in
      begin match family_instance types data arguments with
      | None -> Report.unsupported at "This proof type family instance"
      | Some instance ->
          Ok
            (R.Type.named ~loc:l
               (Qualified_name.raven ~loc:l
                  (Qualified_name.of_string (instance.family_name ^ "." ^ family.member)))
               [])
      end
  | Tconstr (p, arguments, _) when Option.exists (find types p) ~f:is_value_family ->
      let data = Option.value_exn (find types p) in
      let* arguments =
        Result.all
          (List.map (representation_arguments types p arguments) ~f:(typ types ?self ~at))
      in
      begin match self with
      | Some self when declares self p ->
          let source_arguments =
            match desc types t with Tconstr (_, arguments, _) -> arguments | _ -> []
          in
          if
            List.equal Types.eq_type (runtime_parameters self)
              (representation_arguments types p source_arguments)
          then Ok (R.Type.named ~loc:l (R.Name.make ~loc:l "T") [])
          else Report.unsupported at "A nonregular recursive datatype"
      | _ ->
          let path = Option.value data.module_path ~default:[ data.module_name ] in
          let name =
            Qualified_name.{ path = List.drop_last_exn path; name = List.last_exn path }
          in
          Ok (R.Type.named ~loc:l (Qualified_name.raven ~loc:l name) arguments)
      end
  | Tconstr (p, [], _) when Option.exists self ~f:(fun d -> declares d p) ->
      Ok (R.Type.named ~loc:l (R.Name.make ~loc:l "T") [])
  | Tconstr (p, [], _)
    when Option.exists (find types p) ~f:(fun d -> Option.is_some d.backend_type) ->
      let d = Option.value_exn (find types p) in
      Ok
        (R.Type.named ~loc:l
           (Qualified_name.raven ~loc:l (Option.value_exn d.backend_type))
           [])
  | Tconstr (p, _, _)
    when Option.exists (find types p) ~f:(fun d -> Option.is_some d.atomic_procedure) ->
      let d = Option.value_exn (find types p) in
      Ok
        (atomic_carrier ~loc:l ~context:d.atomic_context
           (Option.value_exn d.atomic_procedure))
  | Tconstr (p, [], _) when List.exists types ~f:(fun d -> declares d p) ->
      let d = Option.value_exn (find types p) in
      Ok (R.Type.named ~loc:l (R.Name.make ~loc:l ~path:[ d.module_name ] "T") [])
  (* A witness is one of its tags, whatever types it selects. *)
  | Tconstr (p, _ :: _, _)
    when Option.exists (find types p) ~f:(fun d -> Option.is_some d.witness) ->
      let d = Option.value_exn (find types p) in
      Ok (R.Type.named ~loc:l (R.Name.make ~loc:l ~path:[ d.module_name ] "T") [])
  | Ttuple components ->
      let* components =
        Result.all (List.map components ~f:(fun (_, t) -> typ types ?self ~at t))
      in
      Ok (R.Type.tuple ~loc:l components)
  (* The type of a record label, which is not polymorphic here. *)
  | Tpoly (t, []) -> typ types ?self ~at t
  | Tarrow _ when Option.is_some (find_callback types t) ->
      let data = Option.value_exn (find_callback types t) in
      Ok
        (R.Type.named ~loc:l
           (Qualified_name.raven ~loc:l (Option.value_exn data.backend_type))
           [])
  | _ -> Report.unsupported at (Stdlib.Format.asprintf "The type %a" Printtyp.type_expr t)

(** Instantiates payloads and retains the native owner of dependent constructors. *)
let instantiated types occurrence =
  match desc types occurrence with
  | Tconstr (path, arguments, _) ->
      Option.bind (find types path) ~f:(fun data ->
          Option.bind (instantiate data arguments) ~f:(fun instance ->
              match data.family with
              | None -> Some instance
              | Some family ->
                  Option.map (family_instance types data arguments) ~f:(fun owner ->
                      let member = Qualified_name.of_string family.member in
                      {
                        instance with
                        module_path =
                          Some (String.split owner.family_name ~on:'.' @ member.path);
                      })))
  | _ -> None

(** Traverses represented carriers and their immutable payloads. *)
let fold_families types requested ~init ~f =
  let rec visit seen state typ =
    match desc types typ with
    | Tconstr (path, arguments, _) when is_reference_type path arguments -> state
    | Tconstr (path, arguments, _) ->
        let state = List.fold arguments ~init:state ~f:(visit seen) in
        let data = find types path in
        let state =
          match data with
          | Some data when Option.is_some data.family -> f state data arguments
          | Some _ | None -> state
        in
        if List.mem seen path ~equal:Path.same then state
        else
          begin match Option.bind data ~f:(fun data -> instantiate data arguments) with
          | Some { heap = None; ctors; _ } ->
              List.fold ctors ~init:state ~f:(fun state ctor ->
                  List.fold ctor.args ~init:state ~f:(visit (path :: seen)))
          | Some _ | None -> state
          end
    | Ttuple components ->
        List.fold components ~init:state ~f:(fun state (_, component) ->
            visit seen state component)
    | Tpoly (body, []) -> visit seen state body
    | _ -> state
  in
  List.fold requested ~init ~f:(visit [])

(** Native family instances required by carriers and their immutable payloads. *)
let family_dependencies types requested =
  let _, instances =
    fold_families types requested
      ~init:(Set.empty (module String), [])
      ~f:(fun (names, instances) data arguments ->
        match family_instance types data arguments with
        | None -> (names, instances)
        | Some instance when Set.mem names instance.family_name -> (names, instances)
        | Some instance -> (Set.add names instance.family_name, instance :: instances))
  in
  List.rev instances

(** Dictionary requests needed to supply the indices of native family instances. *)
let family_argument_types types requested =
  let _, arguments =
    fold_families types requested
      ~init:(Set.empty (module Int), [])
      ~f:(fun state data arguments ->
        let arguments =
          Option.bind data.family ~f:(fun family ->
              project_family_arguments family arguments)
          |> Option.value ~default:arguments
        in
        List.fold arguments ~init:state ~f:(fun (seen, arguments) argument ->
            let id = Types.get_id argument in
            if Set.mem seen id then (seen, arguments)
            else (Set.add seen id, argument :: arguments)))
  in
  List.rev arguments

let unique_domain_members members =
  let _, members =
    List.fold members
      ~init:(Set.empty (module String), [])
      ~f:(fun (seen, members) ((name, _) as member) ->
        if Set.mem seen name then (seen, members)
        else (Set.add seen name, member :: members))
  in
  List.rev members

let admissible ~loc types t value =
  Option.map (constraint_name types t) ~f:(fun name ->
      R.Expr.call ~loc
        (Qualified_name.raven ~loc (Qualified_name.of_string name))
        [ value ])

(** Universally chosen result rows promise only constructors required by every choice. *)
let result_type types typ =
  let rec project typ =
    let typ = expand types typ in
    match Types.get_desc typ with
    | Tvar _ | Tunivar _ -> typ
    | Tconstr (path, arguments, memo) ->
        let arguments = List.map arguments ~f:project in
        let arguments =
          match find types path with
          | Some { gadt = Some metadata; witness = None; _ }
            when List.length metadata.roles = List.length arguments ->
              List.map2_exn metadata.roles arguments ~f:(fun role argument ->
                  match (role, Indexed_types.row_tags ~required:true argument) with
                  | Constructor_index, Ok (_, tags) ->
                      let row =
                        Types.create_row
                          ~fields:
                            (List.map tags ~f:(fun tag -> (tag, Types.rf_present None)))
                          ~more:(Btype.newgenty Tnil) ~closed:true ~fixed:None ~name:None
                      in
                      Btype.newgenty (Tvariant row)
                  | Constructor_index, Error () -> argument
                  | (Parameter | Value_index), _ -> argument)
          | _ -> arguments
        in
        Btype.newgenty (Tconstr (path, arguments, memo))
    | description -> Btype.newgenty (Compiler_types.map_desc project description)
  in
  project typ

let result_admissible ~loc types typ value =
  admissible ~loc types (result_type types typ) value

let family_parameters ~loc ~interface (data : t) =
  List.mapi (runtime_parameters data) ~f:(fun index _ ->
      ( R.Ident.make ~loc ("A" ^ Int.to_string index),
        Qualified_name.raven ~loc (Qualified_name.of_string interface) ))

let indexed_dictionary types typ =
  Option.map
    (indexed_instance types (expand types typ))
    ~f:(fun (data, metadata, arguments) ->
      let allowed =
        Option.value
          (Result.ok (Indexed_types.allowed ~result:false metadata arguments))
          ~default:(List.map data.ctors ~f:(fun ctor -> ctor.raven))
        |> List.sort ~compare:String.compare
      in
      (data, allowed))

let refinement_factory_name data allowed =
  let family = Qualified_name.of_string (value_family_name data) in
  let key = framed (family.name :: allowed) in
  String.concat ~sep:"."
    (family.path
    @ [ Fresh_names.for_key ~key:("ValueRefinement$" ^ key) (family.name ^ "$Refined") ])

let refinement_factory (data : t) allowed qualified =
  let l = loc data.at in
  let q text = Qualified_name.raven ~loc:l (Qualified_name.of_string text) in
  let ident text = R.Ident.make ~loc:l text in
  let parameters = family_parameters ~loc:l ~interface:Prelude.value_interface data in
  let arguments =
    List.mapi (runtime_parameters data) ~f:(fun index _ ->
        R.Type.named ~loc:l (q ("A" ^ Int.to_string index)) [])
  in
  let carrier_arguments =
    List.mapi (runtime_parameters data) ~f:(fun index _ ->
        R.Type.named ~loc:l (q ("A" ^ Int.to_string index ^ ".Carrier")) [])
  in
  let carrier =
    R.Type.named ~loc:l
      (q
         (String.concat ~sep:"."
            (Option.value data.module_path ~default:[ data.module_name ])))
      carrier_arguments
  in
  let value = R.Expr.var ~loc:l (R.Name.make ~loc:l "value") in
  let call member arguments =
    R.Expr.call ~loc:l (R.Name.make ~loc:l ~path:[ "Payload" ] member) arguments
  in
  let tags =
    Option.value
      (List.reduce
         (List.map allowed ~f:(fun constructor ->
              R.Expr.is_ ~loc:l value (ident constructor)))
         ~f:(R.Expr.binary ~loc:l Or))
      ~default:(R.Expr.bool ~loc:l false)
  in
  let unrestricted =
    if List.length allowed = List.length data.ctors then call "unrestricted" []
    else R.Expr.bool ~loc:l false
  in
  let factory = value_family_name data in
  Prelude.value_dictionary_with_members ~loc:l ~parameters
    ~name:(Qualified_name.of_string qualified).name ~carrier ~unrestricted
    ~body:(R.Expr.binary ~loc:l And (call "holds" [ value ]) tags)
    ~members:
      [
        R.Member.instance ~loc:l ~def:(q factory, arguments) (ident "Payload") (q factory);
      ]

type domain_node =
  | Domain_function of Types.type_expr * string
  | Value_dictionary of Types.type_expr * string option
  | Refinement_factory of t * string list * string

(** Plans declarations and template requirements with one dependency traversal. *)
let domain_nodes ?(dictionaries = false) types requested =
  let children t =
    match desc types t with
    | Tconstr (path, [ element ], _)
      when Path.same path Predef.path_list || Path.same path Predef.path_option ->
        [ element ]
    | Tconstr (path, arguments, _) when Option.exists (find types path) ~f:is_value_family
      ->
        representation_arguments types path arguments
    | Tconstr (path, [], _) ->
        Option.value_map (find types path) ~default:[] ~f:(fun data ->
            List.concat_map data.ctors ~f:(fun ctor -> ctor.args))
    | Ttuple components -> List.map components ~f:snd
    | _ -> []
  in
  let rec domain (seen, nodes) t =
    match constraint_name types t with
    | _ when Option.is_some (abstract_value_constraint types t) -> (seen, nodes)
    | None -> (seen, nodes)
    | Some name when String.equal name Prelude.in_range || Set.mem seen name ->
        (seen, nodes)
    | Some _ when container types t -> dictionary (seen, nodes) t
    | Some name ->
        let seen, nodes =
          List.fold (children t) ~init:(Set.add seen name, nodes) ~f:domain
        in
        (seen, Domain_function (t, name) :: nodes)
  and dictionary (seen, nodes) t =
    match (supplied_dictionary types t, dictionary_name types t) with
    | Some _, _ -> (seen, nodes)
    | None, None -> (seen, Value_dictionary (t, None) :: nodes)
    | None, Some name when Set.mem seen name -> (seen, nodes)
    | None, Some name ->
        let seen = Set.add seen name in
        let seen, nodes =
          match indexed_dictionary types t with
          | Some (data, allowed) ->
              let factory = refinement_factory_name data allowed in
              if Set.mem seen factory then (seen, nodes)
              else
                ( Set.add seen factory,
                  Refinement_factory (data, allowed, factory) :: nodes )
          | None -> (seen, nodes)
        in
        if String.equal name Prelude.value_int then
          (seen, Value_dictionary (t, Some name) :: nodes)
        else if container types t then
          let seen, nodes = List.fold (children t) ~init:(seen, nodes) ~f:dictionary in
          (seen, Value_dictionary (t, Some name) :: nodes)
        else
          (* A nominal dictionary supplies the carrier of its recursive containers. *)
          domain (seen, Value_dictionary (t, Some name) :: nodes) t
  in
  let _, nodes =
    List.fold requested
      ~init:(Set.empty (module String), [])
      ~f:(if dictionaries then dictionary else domain)
  in
  List.rev nodes

let dictionary_declaration_name types typ name =
  match value_family types typ with
  | Some (data, _)
    when Option.is_none data.library && (not data.mathematical)
         && Option.is_none (indexed_instance types (expand types typ)) ->
      Option.value (String.chop_suffix name ~suffix:".Self") ~default:name
  | _ -> name

(** Each declaration depends on its own carrier, independently of parent containers. *)
let family_domain_dependencies ?(dictionaries = false) types requested =
  List.filter_map (domain_nodes ~dictionaries types requested) ~f:(function
    | Domain_function (typ, name) -> Some (name, family_dependencies types [ typ ])
    | Value_dictionary (typ, Some name) ->
        Some
          (dictionary_declaration_name types typ name, family_dependencies types [ typ ])
    | Value_dictionary (_, None) | Refinement_factory _ -> None)

let refinement_dependencies types requested =
  List.filter_map (domain_nodes ~dictionaries:true types requested) ~f:(function
    | Refinement_factory (data, _, name) -> Some (name, [ value_family_name data ])
    | Value_dictionary (typ, Some name) ->
        Option.map (indexed_dictionary types typ) ~f:(fun (data, allowed) ->
            (name, [ refinement_factory_name data allowed ]))
    | Domain_function _ | Value_dictionary (_, None) -> None)

let requested_refinements types requested =
  List.filter_map (domain_nodes ~dictionaries:true types requested) ~f:(function
    | Refinement_factory (data, allowed, _) -> Some (data, allowed)
    | Domain_function _ | Value_dictionary _ -> None)

(** The monomorphic domain functions needed by the requested carriers. Mathematical
    collections and abstract library carriers retain their own logical contracts. *)
let domain_members ?(dictionaries = false) types requested =
  let conjunction ~loc expressions =
    Option.value
      (List.reduce expressions ~f:(R.Expr.binary ~loc And))
      ~default:(R.Expr.bool ~loc true)
  in
  let definition t qualified =
    let at =
      match desc types t with
      | Tconstr (path, [], _) ->
          Option.value_map (find types path) ~default:Location.none ~f:(fun d -> d.at)
      | _ -> Location.none
    in
    let l = loc at in
    let ident text = R.Ident.make ~loc:l text in
    let value text = R.Expr.var ~loc:l (R.Name.make ~loc:l text) in
    let x = value "source$value" in
    let holds t expression = admissible ~loc:l types t expression in
    let conjuncts terms = conjunction ~loc:l (List.filter_opt terms) in
    let datatype_cases ctors =
      List.map ctors ~f:(fun ctor ->
          let arguments = List.mapi ctor.args ~f:(fun i _ -> "part$" ^ Int.to_string i) in
          ( R.Expr.Case (ident ctor.raven, List.map arguments ~f:ident),
            conjuncts
              (List.map2_exn ctor.args arguments ~f:(fun t name -> holds t (value name)))
          ))
    in
    let body =
      match desc types t with
      | Tconstr (path, [], _) ->
          begin match find types path with
          | Some data when data.empty -> R.Expr.bool ~loc:l false
          | Some data -> R.Expr.match_ ~loc:l x (datatype_cases data.ctors)
          | None -> R.Expr.bool ~loc:l true
          end
      | _ -> R.Expr.bool ~loc:l true
    in
    let* carrier = typ types ~at t in
    let name = Qualified_name.of_string qualified in
    Ok
      (R.Member.callable
         (R.Callable.func ~loc:l
            ~formals:[ R.Var.make ~loc:l (ident "source$value") carrier ]
            ~returns:
              [ R.Var.make ~loc:l (ident "source$admissible") (R.Type.bool ~loc:l) ]
            (ident name.name) (Some body)))
  in
  let dictionary_definition t qualified =
    let l = loc Location.none in
    let q text = Qualified_name.raven ~loc:l (Qualified_name.of_string text) in
    let ident text = R.Ident.make ~loc:l text in
    let module_arg t =
      match dictionary_name types t with
      | Some dictionary -> Ok (R.Type.named ~loc:l (q dictionary) [])
      | None -> Report.unsupported Location.none "This value dictionary's carrier"
    in
    let* factory, arguments =
      match desc types t with
      | Tconstr (path, [ element ], _) when Path.same path Predef.path_list ->
          let* argument = module_arg element in
          Ok (Some Prelude.value_list, [ argument ])
      | Tconstr (path, [ element ], _) when Path.same path Predef.path_option ->
          let* argument = module_arg element in
          Ok (Some Prelude.value_option, [ argument ])
      | Tconstr (path, arguments, _)
        when Option.exists (find types path) ~f:is_value_family ->
          let data = Option.value_exn (find types path) in
          let* arguments =
            Result.all
              (List.map (representation_arguments types path arguments) ~f:module_arg)
          in
          Ok (Some (value_family_name data), arguments)
      | Ttuple components ->
          let* arguments =
            Result.all (List.map components ~f:(fun (_, t) -> module_arg t))
          in
          Ok (Some (Prelude.value_tuple (List.length components)), arguments)
      | _ -> Ok (None, [])
    in
    let name = Qualified_name.of_string qualified in
    match indexed_dictionary types t with
    | Some (data, allowed) ->
        let factory = refinement_factory_name data allowed in
        Ok
          (R.Member.instance ~loc:l
             ~def:(q factory, arguments)
             (ident name.name) (q factory))
    | None -> (
        match factory with
        | Some factory ->
            Ok
              (R.Member.instance ~loc:l
                 ~def:(q factory, arguments)
                 (ident name.name) (q factory))
        | None ->
            let* carrier = typ types ~at:Location.none t in
            let value = R.Expr.var ~loc:l (R.Name.make ~loc:l "value") in
            let body =
              Option.value
                (admissible ~loc:l types t value)
                ~default:(R.Expr.bool ~loc:l true)
            in
            Ok
              (Prelude.value_dictionary ~loc:l ~name:name.name ~carrier
                 ~unrestricted:(R.Expr.bool ~loc:l (not (has_domain types t)))
                 ~body))
  in
  let require_identity t =
    match domain_identity types t with
    | Some identity -> Ok identity
    | None ->
        Report.unsupported Location.none
          "A source value domain combining incompatible symbolic scopes"
  in
  let* members =
    Result.all
      (List.map (domain_nodes ~dictionaries types requested) ~f:(function
        | Refinement_factory (data, allowed, name) ->
            Ok (Some (name, refinement_factory data allowed name))
        | Value_dictionary (_, None) ->
            Report.unsupported Location.none "This source value dictionary"
        | Value_dictionary (_, Some name) when String.equal name Prelude.value_int ->
            Ok None
        | Value_dictionary (t, Some name) ->
            let* _ = require_identity t in
            let name = dictionary_declaration_name types t name in
            let* member = dictionary_definition t name in
            Ok (Some (name, member))
        | Domain_function (t, name) ->
            let* _ = require_identity t in
            let* member = definition t name in
            Ok (Some (name, member))))
  in
  Ok (List.filter_opt members)

type value_template =
  | Int_dictionary
  | List_dictionary
  | Option_dictionary
  | Tuple_dictionary of int

let value_templates ?(dictionaries = false) types requested =
  List.filter_map (domain_nodes ~dictionaries types requested) ~f:(function
    | Domain_function _ | Value_dictionary (_, None) | Refinement_factory _ -> None
    | Value_dictionary (t, Some _) -> (
        if is_int types t then Some Int_dictionary
        else
          match desc types t with
          | Tconstr (path, [ _ ], _) when Path.same path Predef.path_list ->
              Some List_dictionary
          | Tconstr (path, [ _ ], _) when Path.same path Predef.path_option ->
              Some Option_dictionary
          | Ttuple components -> Some (Tuple_dictionary (List.length components))
          | _ -> None))
  |> List.dedup_and_sort ~compare:Poly.compare

(** Runtime fields preserve their source value domain; mathematical ghost fields retain
    scalar integer bounds. *)
let field_member ?(ghost = false) types ~loc name typ (t : Types.type_expr) =
  let constraint_ =
    if ghost then Option.some_if (is_int types t) Prelude.in_range
    else constraint_name types t
  in
  let where =
    Option.map constraint_ ~f:(fun name ->
        Qualified_name.raven ~loc (Qualified_name.of_string name))
  in
  R.Member.field ~loc ~ghost ?where (R.Ident.make ~loc name) typ

(** Whether the values of type [t] are immediate or references, so that physical equality
    on them is equality: integers, booleans, unit, references, and variants whose
    constructors are all constant. *)
let rec immediate (types : t list) (t : Types.type_expr) =
  match desc types t with
  | Tconstr (p, [], _)
    when Path.same p Predef.path_int || Path.same p Predef.path_bool
         || Path.same p Predef.path_unit ->
      true
  | Tconstr (p, arguments, _) when is_reference_type p arguments -> true
  | Tconstr (p, [], _) when is_ghost p -> true
  | Tconstr (p, _, _)
    when Option.exists (find types p) ~f:(fun d -> Option.is_some d.heap) ->
      true
  | Tconstr (p, arguments, _) ->
      begin match
        Option.bind (find types p) ~f:(fun data -> instantiate data arguments)
      with
      | Some { heap = Some _; _ } -> true
      | Some { unboxed = true; ctors = [ { args = [ payload ]; _ } ]; _ } ->
          immediate types payload
      | Some { ctors = _ :: _ as ctors; _ } ->
          List.for_all ctors ~f:(fun c ->
              List.is_empty c.args || Option.is_some c.inline_record)
      | _ -> false
      end
  | Tpoly (t, []) -> immediate types t
  | _ -> false

(** Whether values of type [t] may contain references. *)
let has_refs (types : t list) (t : Types.type_expr) =
  let rec go seen t =
    match desc types t with
    | Tvar _ | Tunivar _ -> true
    | Tconstr (p, arguments, _) when is_reference_type p arguments -> true
    | Tconstr (p, [], _) when is_ghost p -> true
    | Tconstr (p, args, _) -> begin
        List.exists args ~f:(go seen)
        ||
        match find types p with
        | Some { heap = Some _; _ } -> true
        | Some { library = Some _; _ } -> true
        | Some d when not (List.mem seen p ~equal:Path.same) ->
            List.exists d.ctors ~f:(fun c -> List.exists c.args ~f:(go (p :: seen)))
        | _ -> false
      end
    | Ttuple components -> List.exists components ~f:(fun (_, t) -> go seen t)
    | Tpoly (t, []) -> go seen t
    | _ -> false
  in
  go [] t

(** Whether values of [t] contain floats, whose comparisons Raven does not model. *)
let has_floats (types : t list) (t : Types.type_expr) =
  let rec go seen t =
    match desc types t with
    | Tconstr (p, [], _) when Path.same p Predef.path_float -> true
    | Tconstr (p, args, _) -> begin
        List.exists args ~f:(go seen)
        ||
        match find types p with
        | Some d when not (List.mem seen p ~equal:Path.same) ->
            List.exists d.ctors ~f:(fun c -> List.exists c.args ~f:(go (p :: seen)))
        | _ -> false
      end
    | Ttuple components -> List.exists components ~f:(fun (_, t) -> go seen t)
    | Tpoly (t, []) -> go seen t
    | _ -> false
  in
  go [] t

(** The field of the record type of [label], and whether its record is a reference. *)
let find_label (types : t list) (label : Data_types.label_description) =
  match Types.get_desc label.lbl_res with
  | Tconstr (p, _, _) -> Option.map (find types p) ~f:(fun d -> d)
  | _ -> None

(** A field family is nominal in its declaration and indexed by its stored domain. *)
let record_field_family (field : field) =
  let name = Qualified_name.of_string field.raven_field in
  Qualified_name.to_string { name with name = "Field$" ^ name.name }

let record_field_member types ~at (field : field) =
  let l = loc at in
  if field.generic then
    let family = Qualified_name.of_string (record_field_family field) in
    let value text = R.Name.make ~loc:l ~path:[ "V" ] text in
    Ok
      (R.Member.module_ ~loc:l
         ~params:[ (R.Ident.make ~loc:l "V", R.Name.make ~loc:l Prelude.value_interface) ]
         (R.Ident.make ~loc:l family.name)
         [
           R.Member.field ~loc:l ~where:(value "holds") (R.Ident.make ~loc:l "value")
             (R.Type.named ~loc:l (value "Carrier") []);
         ])
  else
    let* typ = typ types ~at field.typ in
    let name = (Qualified_name.of_string field.raven_field).name in
    Ok (field_member types ~loc:l name typ field.typ)

(** The fields declaring heap record layouts, including their generic families. *)
let fields ?declarations (types : t list) : (R.Member.t list, Report.error) Result.t =
  Result.all
    (List.concat_map (Option.value declarations ~default:types) ~f:(fun data ->
         List.map (all_fields data) ~f:(record_field_member types ~at:data.at)))

(** Canonical dictionaries for source datatypes and imported abstract families. *)
let value_family_members types (data : t) =
  if not (is_value_family data) then Ok ([], [])
  else
    let l = loc data.at in
    let ident text = R.Ident.make ~loc:l text in
    let name text = Qualified_name.raven ~loc:l (Qualified_name.of_string text) in
    let call text arguments = R.Expr.call ~loc:l (name text) arguments in
    let qualified = value_family_name data in
    let owner = String.split qualified ~on:'.' in
    let leaf = List.last_exn owner in
    let parameters = family_parameters ~loc:l ~interface:Prelude.value_interface data in
    let arguments =
      List.mapi (runtime_parameters data) ~f:(fun index _ ->
          R.Type.named ~loc:l
            (R.Name.make ~loc:l ~path:[ "A" ^ Int.to_string index ] "Carrier")
            [])
    in
    let carrier_path = Option.value data.module_path ~default:[ data.module_name ] in
    let carrier =
      R.Type.named ~loc:l (name (String.concat ~sep:"." carrier_path)) arguments
    in
    let own_carrier = R.Type.named ~loc:l (name "Carrier") [] in
    if data.mathematical then
      Ok
        ( [
            ( qualified,
              Prelude.value_dictionary_parameters ~loc:l ~parameters ~name:leaf ~carrier
                ~unrestricted:(R.Expr.bool ~loc:l true) ~body:(R.Expr.bool ~loc:l true) );
          ],
          [] )
    else if Option.is_some data.library then
      Ok
        ( [
            ( qualified,
              R.Member.module_ ~loc:l ~params:parameters
                ~implements:[ (name Prelude.value_interface, []) ]
                (ident leaf)
                [
                  R.Member.type_ ~loc:l ~rep:true (ident "Carrier") (Some carrier);
                  R.Member.callable
                    (R.Callable.func ~loc:l
                       ~returns:
                         [ R.Var.make ~loc:l (ident "result") (R.Type.bool ~loc:l) ]
                       (ident "unrestricted")
                       (Some (R.Expr.bool ~loc:l false)));
                  R.Member.free
                    (R.Member.callable
                       (R.Callable.func ~loc:l
                          ~formals:[ R.Var.make ~loc:l (ident "value") own_carrier ]
                          ~returns:
                            [ R.Var.make ~loc:l (ident "result") (R.Type.bool ~loc:l) ]
                          ~ensures:
                            [
                              R.Spec.make
                                (R.Expr.binary ~loc:l Impl (call "unrestricted" [])
                                   (R.Expr.var ~loc:l (name "result")));
                            ]
                          (ident "holds") None));
                ] );
          ],
          [] )
    else
      let variables =
        List.mapi (runtime_parameters data) ~f:(fun index variable ->
            variable_type ~variable ~owner
              ~parameter:("A" ^ Int.to_string index)
              ~at:data.at)
      in
      let recursive =
        {
          data with
          value_constraint =
            Some Qualified_name.{ path = owner @ [ "Self" ]; name = "holds" };
        }
      in
      let types = (recursive :: variables) @ types in
      let payloads = List.concat_map data.ctors ~f:(fun ctor -> ctor.args) in
      let* dependencies = domain_members ~dictionaries:true types payloads in
      let local, external_ =
        List.partition_tf dependencies ~f:(fun (qualified, _) ->
            List.equal String.equal (Qualified_name.of_string qualified).path owner)
      in
      let conjunction terms =
        Option.value
          (List.reduce terms ~f:(R.Expr.binary ~loc:l And))
          ~default:(R.Expr.bool ~loc:l true)
      in
      let rec unrestricted typ =
        match desc types typ with
        | Tconstr (path, arguments, _) when declares data path ->
            if List.equal Types.eq_type data.parameters arguments then
              Ok (R.Expr.bool ~loc:l true)
            else Report.unsupported data.at "A nonregular recursive datatype"
        | Tconstr (path, [ element ], _)
          when Path.same path Predef.path_list || Path.same path Predef.path_option ->
            unrestricted element
        | Ttuple components ->
            Result.map
              (Result.all (List.map components ~f:(fun (_, typ) -> unrestricted typ)))
              ~f:conjunction
        | _ when not (has_domain types typ) -> Ok (R.Expr.bool ~loc:l true)
        | _ ->
            begin match dictionary_name types typ with
            | Some dictionary -> Ok (call (dictionary ^ ".unrestricted") [])
            | None -> Report.unsupported data.at "This datatype payload dictionary"
            end
      in
      let* unrestricted =
        if data.empty then Ok (R.Expr.bool ~loc:l false)
        else Result.map (Result.all (List.map payloads ~f:unrestricted)) ~f:conjunction
      in
      let value text = R.Expr.var ~loc:l (name text) in
      let body =
        if data.empty then R.Expr.bool ~loc:l false
        else
          R.Expr.match_ ~loc:l (value "value")
            (List.map data.ctors ~f:(fun ctor ->
                 let arguments =
                   List.mapi ctor.args ~f:(fun index _ -> "part$" ^ Int.to_string index)
                 in
                 ( R.Expr.Case (ident ctor.raven, List.map arguments ~f:ident),
                   conjunction
                     (List.filter_opt
                        (List.map2_exn ctor.args arguments ~f:(fun typ argument ->
                             admissible ~loc:l types typ (value argument)))) )))
      in
      let facade =
        Prelude.value_dictionary ~loc:l ~name:"Self"
          ~carrier:(R.Type.named ~loc:l (name (qualified ^ ".Carrier")) [])
          ~unrestricted:(call (qualified ^ ".unrestricted") [])
          ~body:(call (qualified ^ ".holds") [ value "value" ])
      in
      let factory =
        Prelude.value_dictionary_with_members ~loc:l ~parameters ~name:leaf ~carrier
          ~unrestricted
          ~body:
            (R.Expr.ite ~loc:l (call "unrestricted" []) (R.Expr.bool ~loc:l true) body)
          ~members:(facade :: List.map local ~f:snd)
      in
      Ok
        ( external_ @ [ (qualified, factory) ],
          value_templates ~dictionaries:true types payloads )

let needs_module (d : t) = Option.is_none d.heap && Option.is_none d.alias

(** The module declaring [d], given the data types declared before it. *)
let member ?(parameters = true) (types : t list) (d : t) :
    (R.Member.t, Report.error) Result.t =
  let l = loc d.at in
  let variables =
    List.mapi
      (if parameters then runtime_parameters d else [])
      ~f:(fun index variable ->
        let parameter = "A" ^ Int.to_string index in
        {
          (variable_type ~variable ~owner:[] ~parameter ~at:d.at) with
          backend_type = Some Qualified_name.{ path = [ parameter ]; name = "T" };
          value_constraint = None;
        })
  in
  let types = variables @ types in
  let variant (c : ctor) =
    let* args =
      Result.all
        (List.map2_exn c.fields c.args ~f:(fun field t ->
             let* t = typ types ~self:d ~at:d.at t in
             Ok (R.Ident.make ~loc:l field, t)))
    in
    Ok (R.Type.variant ~loc:l (R.Ident.make ~loc:l c.raven) args)
  in
  let* variants = Result.all (List.map d.ctors ~f:variant) in
  let t =
    match d.library with
    | Some _ ->
        R.Member.free
          (R.Member.type_ ~loc:l ~rep:(is_value_family d) (R.Ident.make ~loc:l "T") None)
    | None ->
        R.Member.type_ ~loc:l ~rep:(is_value_family d) (R.Ident.make ~loc:l "T")
          (Some (if d.empty then R.Type.tuple ~loc:l [] else R.Type.data ~loc:l variants))
  in
  let domain =
    match (d.library, d.value_constraint) with
    | _ when is_value_family d -> []
    | Some _, Some constraint_ ->
        [
          R.Member.free
            (R.Member.callable
               (R.Callable.func ~loc:l
                  ~formals:
                    [
                      R.Var.make ~loc:l
                        (R.Ident.make ~loc:l "source$value")
                        (R.Type.named ~loc:l (R.Name.make ~loc:l "T") []);
                    ]
                  ~returns:
                    [
                      R.Var.make ~loc:l
                        (R.Ident.make ~loc:l "source$admissible")
                        (R.Type.bool ~loc:l);
                    ]
                  (R.Ident.make ~loc:l constraint_.Qualified_name.name)
                  None));
        ]
    | None, _ | Some _, None -> []
  in
  let params =
    if is_value_family d then family_parameters ~loc:l ~interface:"Library.Type" d else []
  in
  Ok (R.Member.module_ ~loc:l ~params (R.Ident.make ~loc:l d.module_name) (t :: domain))
