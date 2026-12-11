(** The second phase of a program's translation: resources and their layouts, data types,
    declarations and modules, the fields and primitives used, and the predicates. *)

open Base
open Translate_context
open Procedures
open Program_items
open Proof_declarations

type t = {
  source : Source.t;
  all_resources : Source.proof_resource list;
  all_resource_views : Source.proof_resource list;
  private_ra_types : (Generic_proofs.t * Datatypes.t) list;
  proof_assets :
    Proof_scopes.scope option -> Source.proof_resource list * Source.proof_field list;
  layouts : Result_layouts.t list;
  frozen_fields : Frozen_fields.t;
  frozen_parameters : Frozen_parameters.t;
  checked_modules : Checked_modules.t list;
  checked_operations : Program_items.checked_operation list;
  pure : Procedures.func list;
  polymorphic_functions : Polymorphic_functions.t list;
  generic_predicates : Generic_predicates.t list;
  generic_predicate_workers : Generic_predicates.t list;
  runtime_destinations : Module_context.destination list;
  procedure_signatures : (Base.string * Translate_context.procedure_signature) list;
  atomic_operations : (Source.proof_au * Procedures.func) list;
  tasks : Task_facades.t list;
  token_types : Datatypes.t list;
  generic_models : Datatypes.t list;
  resource_types : Datatypes.t list;
  types : Datatypes.t list;
  native_resource_members : (Base.string * Translate_context.R.Member.t) list;
  generic_resource_workers : (Generic_parameters.t * R.Member.t list) list;
  generic_resource_uses : Worker_groups.use list;
      (** The families that generic resource workers apply or alias. *)
  generic_model_workers : (Generic_parameters.t * R.Member.t list) list;
  imported_resource_members : Translate_context.R.Member.t list;
  public_resource_members : (Source.proof_resource * Translate_context.R.Member.t) list;
  deferred_native_resource_members : Translate_context.R.Member.t list;
  pending_declarations : (Base.string list * Datatypes.R.Member.t list) list;
      (** The declarations not emitted yet, each with the layouts it needs. *)
  modules : Datatypes.R.Member.t list;
  fields : Datatypes.R.Member.t list;
  pending_fields : (Base.string list * Datatypes.R.Member.t list) list;
  functions : Base.string Path_bindings.t;
  lifted : (string * (int * Ident.t list * Ident.t option)) list;
  ocaml_env : Env.t;
  scoped_proofs : Proof_bindings.t;
  scoped_inputs : (string * int) list;
  predicates :
    (Location.t
    * Translate_context.S.predicate
    * Program_items.definition
    * Types.type_expr list)
    list;
  library_preds :
    (Library_modules.t * Caravan_spec.Spec_ast.predicate * Types.type_expr list) list;
  procedures : (Ident.t * string) list;
  generic_procedures : (string * string) list;
}

let same_scope a b =
  Option.equal
    (fun a b -> Option.equal Path.same a.Proof_scopes.owner b.Proof_scopes.owner)
    a b

let view_owners ~scope_of ~environment predicates (view, value, view_types) =
  let scope = scope_of view.S.pred_name.pid_str in
  let state_names =
    List.filter_map (term_references [] value) ~f:(function
      | S.Qid id
        when not
               (List.exists view.pred_params ~f:(fun (parameter, _) ->
                    String.equal parameter.S.pid_str id.pid_str)) ->
          Option.some_if
            (List.exists predicates ~f:(fun (_, predicate, definition, _) ->
                 same_scope scope (scope_of predicate.S.pred_name.pid_str)
                 &&
                 match definition with
                 | Invariant { state; _ } -> String.equal state id.pid_str
                 | Abstract | Body _ | Direct_invariant _ | View _ -> false))
            id.pid_str
      | Qid _ | Qdot _ -> None)
  in
  List.filter_map predicates ~f:(fun (_, predicate, definition, parameters) ->
      match definition with
      | Invariant { state; _ }
        when same_scope scope (scope_of predicate.S.pred_name.pid_str)
             && List.length parameters = List.length view_types - 1
             && Ctype.is_equal environment true parameters (List.drop_last_exn view_types)
             && (List.is_empty state_names
                || List.mem state_names state ~equal:String.equal) ->
          Some predicate.S.pred_name.pid_str
      | Abstract | Body _ | Direct_invariant _ | Invariant _ | View _ -> None)

let asset_worker ~(asset_context : Path.t option -> Module_context.t) owner =
  (asset_context owner).worker

let resource_binding ~(untyped_scoped_proofs : Proof_bindings.t) resource =
  List.find untyped_scoped_proofs.bindings ~f:(fun binding ->
      match binding.Proof_bindings.kind with
      | Resource actual -> Ident.same actual.resource_id resource.Source.resource_id
      | _ -> false)

let resource_view ~(untyped_scoped_proofs : Proof_bindings.t) ~scope resource =
  let resource_binding = resource_binding ~untyped_scoped_proofs in
  match resource_binding resource with
  | Some binding when Proof_bindings.opaque_at untyped_scoped_proofs ~scope binding ->
      Option.value resource.resource_public ~default:resource
  | None ->
      begin match
        List.find untyped_scoped_proofs.applications ~f:(fun view ->
            Path.same
              (Path.Pdot (view.Proof_bindings.path, view.source.entry.name.pid_str))
              resource.Source.resource_path)
      with
      | Some view when Proof_bindings.application_opaque untyped_scoped_proofs ~scope view
        ->
          Option.value resource.resource_public ~default:resource
      | Some _ | None -> resource
      end
  | Some _ -> resource

let is_pure ~(pure : Procedures.func list) (f : func) =
  List.exists pure ~f:(fun g -> Ident.same g.id f.id)

let procedure_stem ~(generic_procedures : (string * string) list) group stem =
  List.Assoc.find_exn generic_procedures
    (group.Generic_modules.name ^ "." ^ stem)
    ~equal:String.equal

let pure_name ~(generics : Generic_modules.t list) f =
  match Generic_modules.member generics f.id with
  | None -> f.raven_name
  | Some (_, application, stem) -> application.name ^ "." ^ stem

let pure_reference ~(generics : Generic_modules.t list) f =
  let pure_name = pure_name ~generics in
  match Generic_modules.member generics f.id with
  | None -> Qualified_name.{ path = []; name = f.raven_name }
  | Some _ -> Qualified_name.of_string (pure_name f)

let proc_name ~(procedures : (Ident.t * string) list) (f : func) =
  List.Assoc.find_exn procedures f.id ~equal:Ident.same

let function_worker polymorphic_functions (f : func) =
  List.find polymorphic_functions ~f:(fun worker ->
      Ident.same worker.Polymorphic_functions.id f.id)

(** The function-valued parameters among [parameters], by their positions, identifiers,
    names, types and locations, of the function [name] with [contract] in [environment],
    each with the callback clause of the contract that its name heads. *)
let rec callbacks_of_parameters types ~name ~(contract : S.contract option) ~environment
    parameters =
  let clauses = Option.value_map contract ~default:[] ~f:(fun c -> c.S.callbacks) in
  let named = List.map parameters ~f:(fun (_, _, x, typ, at) -> (x, typ, at)) in
  let parameters =
    List.filter parameters ~f:(fun (_, _, _, typ, _) ->
        match Types.get_desc (Datatypes.expand types typ) with
        | Tarrow _ -> true
        | _ -> false)
  in
  let clause_name (clause : S.callback) =
    Option.map clause.callback_contract.header ~f:(fun h -> h.S.hd_name)
  in
  let* () =
    Result.all_unit
      (List.map clauses ~f:(fun clause ->
           match clause_name clause with
           | Some callback
             when List.exists parameters ~f:(fun (_, _, source, _, _) ->
                      String.equal source callback.pid_str) ->
               Ok ()
           | Some callback ->
               error callback.pid_loc
                 (Printf.sprintf "%s is not a function-valued parameter of %s"
                    callback.pid_str name)
           | None -> error clause.callback_loc "A callback clause needs a header"))
  in
  (* In the order of their clauses, as [S.callback_parameters] passes their environments. *)
  let clause_index (_, _, source, _, _) =
    List.findi clauses ~f:(fun _ clause ->
        Option.exists (clause_name clause) ~f:(fun callback ->
            String.equal callback.pid_str source))
    |> Option.value_map ~default:(List.length clauses) ~f:fst
  in
  let parameters =
    List.stable_sort parameters ~compare:(fun a b ->
        Int.compare (clause_index a) (clause_index b))
  in
  Result.all
    (List.map parameters ~f:(fun (position, id, source, typ, at) ->
         match
           List.filter clauses ~f:(fun clause ->
               Option.exists (clause_name clause) ~f:(fun callback ->
                   String.equal callback.pid_str source))
         with
         | [ clause ] ->
             let* outer, clause_contract =
               Callback_lifting.outer_names ~contract ~parameters:named
                 clause.callback_contract
             in
             let* nested =
               nested_callbacks types ~name:source ~environment typ clause_contract
             in
             Ok
               Polymorphic_functions.
                 {
                   callback_parameter = id;
                   callback_name = source;
                   callback_type = typ;
                   callback_contract = clause_contract;
                   callback_position = position;
                   callback_raises =
                     Option.map
                       (Callback_lifting.raising_set
                          ~resolve:(Exceptions.resolver types environment)
                          clause_contract)
                       ~f:(function
                         | State.Raises keys -> `Exceptions keys | Raises_any -> `Any);
                   callback_outer = outer;
                   callback_nested = nested;
                 }
         | [] ->
             error at
               (Printf.sprintf "The function-valued parameter %s needs a callback clause"
                  source)
         | _ :: clause :: _ ->
             error clause.callback_loc
               (Printf.sprintf "%s has more than one callback clause" source)))

(** The function-valued parameters of the callback [name] of type [typ], each with the
    nested callback clause of its [clause] that its name heads. *)
and nested_callbacks types ~name ~environment typ (clause : S.contract) =
  let rec arguments t =
    match Types.get_desc (Datatypes.expand types t) with
    | Tarrow (_, argument, result, _) -> argument :: arguments result
    | _ -> []
  in
  let named = Option.value_map clause.header ~default:[] ~f:(fun h -> h.S.hd_args) in
  let parameters =
    List.filter_mapi (arguments typ) ~f:(fun position t ->
        match List.nth named position with
        | Some (S.Lvar x) ->
            Some (position, Ident.create_local x.pid_str, x.pid_str, t, x.pid_loc)
        | _ -> None)
  in
  let* nested =
    callbacks_of_parameters types ~name ~contract:(Some clause) ~environment parameters
  in
  let at =
    Option.value_map clause.header ~default:Location.none ~f:(fun h ->
        h.S.hd_name.pid_loc)
  in
  let unsupported_if condition what = if condition then unsupported at what else Ok () in
  let* () =
    unsupported_if
      (not (List.is_empty nested || List.is_empty clause.given))
      "Given predicates of a callback with nested callbacks"
  in
  (* A nested clause may name what the callback is passed, its implicit parameters, but
     not its arguments. *)
  let* () =
    unsupported_if
      (List.exists nested ~f:(fun (c : Polymorphic_functions.callback) ->
           Callback_lifting.names_carried c.callback_contract
           || List.exists c.callback_outer ~f:(fun x ->
               List.exists parameters ~f:(fun (_, _, y, _, _) -> String.equal x y))))
      "A nested callback clause that names the carried value or the callback's parameters"
  in
  Ok nested

(** The function-valued parameters of [f], each with the callback clause of its contract
    that its name heads. *)
let callbacks_of ?outer types (f : func) =
  (* A lifted lambda calls the callbacks of [outer] it captures as [outer]'s own. *)
  let outer_callback id =
    List.mem f.captured id ~equal:Ident.same
    && Option.exists outer ~f:(fun (outer : func) ->
        Option.exists outer.contract ~f:(fun c ->
            List.exists c.S.callbacks ~f:(fun clause ->
                Option.exists clause.S.callback_contract.header ~f:(fun h ->
                    String.equal h.S.hd_name.pid_str (Ident.name id)))))
  in
  callbacks_of_parameters types ~name:(Ident.name f.id) ~contract:f.contract
    ~environment:f.environment
    (List.filter_mapi f.params ~f:(fun position parameter ->
         match parameter.Typedtree.fp_kind with
         | Tparam_pat { pat_desc = Tpat_var (id, name, _); pat_type; pat_loc; _ }
           when not (outer_callback id) ->
             Some (position, id, name.txt, pat_type, pat_loc)
         | Tparam_pat _ | Tparam_optional_default _ -> None))

let parameter_types (f : func) =
  List.filter_map f.params ~f:(fun parameter ->
      match parameter.Typedtree.fp_kind with
      | Tparam_pat pattern | Tparam_optional_default (pattern, _) -> Some pattern.pat_type)

let specialize_continuations (scopes : Program_scopes.t) =
  let* funcs =
    all scopes.funcs ~f:(fun f ->
        match (f.role, f.lexical_owner) with
        | Some _, Some owner ->
            let* outer =
              Report.expect ~at:f.loc
                ("The lexical owner of " ^ Ident.name f.id)
                (List.find scopes.funcs ~f:(fun outer -> Ident.same outer.id owner))
            in
            let* local =
              Polymorphic_functions.discover ~excluded:[ outer.scheme_type ]
                ~expand:(Datatypes.expand scopes.types)
                ~project:(Datatypes.representation_arguments scopes.types)
                ~at:f.loc f.scheme_type
            in
            if List.is_empty local.variables then Ok f
            else
              let* source_scheme =
                Polymorphic_functions.discover ~additional:(parameter_types f)
                  ~expand:(Datatypes.expand scopes.types)
                  ~project:(Datatypes.representation_arguments scopes.types)
                  ~at:f.loc f.scheme_type
              in
              let* _, _, _, specialization =
                Procedures.ghost_signature ~flexible:local.variables ~types:scopes.types
                  ~parameters:source_scheme.variables f
              in
              let specialization =
                List.filter specialization ~f:(fun (left, right) ->
                    not (Types.eq_type left right))
              in
              if List.is_empty specialization then Ok f
              else
                let parameters, arguments = List.unzip specialization in
                let* project =
                  Report.expect ~at:f.loc "A type argument for each specialized variable"
                    (Datatypes.substitution parameters arguments)
                in
                let mapper = Source_type_map.typed_mapper ~f:project in
                let params =
                  List.map f.params ~f:(fun parameter ->
                      let fp_kind =
                        match parameter.Typedtree.fp_kind with
                        | Tparam_pat pattern ->
                            Typedtree.Tparam_pat (mapper.pat mapper pattern)
                        | Tparam_optional_default (pattern, default) ->
                            Tparam_optional_default
                              (mapper.pat mapper pattern, mapper.expr mapper default)
                      in
                      { parameter with fp_kind })
                in
                Ok
                  {
                    f with
                    params;
                    body = mapper.expr mapper f.body;
                    scheme_type = project f.scheme_type;
                    source_scheme = Some source_scheme;
                  }
        | None, _ | Some _, None -> Ok f)
  in
  Ok { scopes with funcs }

let applied_function_worker ~generics ~polymorphic_functions ~groups ~canonical (f : func)
    =
  match Generic_modules.member generics f.id with
  | None -> function_worker polymorphic_functions f
  | Some (group, application, stem) ->
      let source =
        List.find_map group.body_members ~f:(fun (source, target) ->
            Option.some_if (String.equal stem target) source)
      in
      let representative =
        Option.bind source ~f:(fun source ->
            List.Assoc.find group.representative.body_members source ~equal:String.equal)
      in
      Option.bind representative ~f:(fun id ->
          List.find polymorphic_functions ~f:(fun worker ->
              Ident.same worker.Polymorphic_functions.id id))
      |> Option.map ~f:(fun (worker : Polymorphic_functions.t) ->
          if List.exists groups ~f:(phys_equal group) then worker
          else
            {
              worker with
              name =
                canonical
                  (application.name ^ "." ^ (Qualified_name.of_string worker.name).name);
            })

let enclosing_worker polymorphic_functions (f : func) =
  match function_worker polymorphic_functions f with
  | Some _ as worker -> worker
  | None ->
      Option.bind f.lexical_owner ~f:(fun id ->
          List.find polymorphic_functions ~f:(fun worker ->
              Ident.same worker.Polymorphic_functions.id id))

(** The environment types of [worker]'s callback parameters and its carried type, those of
    its closure module. *)
let callback_types (worker : Polymorphic_functions.t) =
  Program_items.carried_and_environment_types
    ~path:(String.split worker.name ~on:'.' @ [ Polymorphic_functions.closure_parameter ])
    worker

let function_types polymorphic_functions f types =
  (* A universal procedure has its universal result as its index types. *)
  let types =
    match f.universal with
    | Some universal ->
        List.map universal.newtypes ~f:(fun (id, body) -> Datatypes.local_alias id body)
        @ types
    | None -> types
  in
  match enclosing_worker polymorphic_functions f with
  | None -> types
  | Some worker ->
      List.mapi worker.scheme.variables ~f:(fun index variable ->
          let data =
            Datatypes.variable_type ~variable
              ~owner:(String.split worker.name ~on:'.')
              ~parameter:("A" ^ Int.to_string index)
              ~at:worker.loc
          in
          Datatypes.bind_local_variable f.body.exp_env data)
      @ callback_types worker @ types

let predicate_destination ~generic_predicates ~declaration_context key =
  let parent = (declaration_context key).Module_context.destination in
  match Generic_predicates.find generic_predicates key with
  | None -> parent
  | Some predicate -> Module_context.Proof_worker (predicate, parent)

let worker_member polymorphic_functions f target =
  match enclosing_worker polymorphic_functions f with
  | None -> target
  | Some worker -> worker.name ^ "." ^ (Qualified_name.of_string target).name

let body_proc_name ?(polymorphic_functions = []) ~(generics : Generic_modules.t list)
    ~(generic_procedures : (string * string) list) ~(procedures : (Ident.t * string) list)
    f =
  let procedure_stem = procedure_stem ~generic_procedures in
  let proc_name = proc_name ~procedures in
  worker_member polymorphic_functions f
    (match Generic_modules.member generics f.id with
    | None ->
        begin match Option.bind f.lexical_owner ~f:(Generic_modules.member generics) with
        | Some (group, _, _) ->
            group.name ^ "." ^ (Qualified_name.of_string (proc_name f)).name
        | None -> proc_name f
        end
    | Some (group, _, stem) -> group.name ^ "." ^ procedure_stem group stem)

let body_pure_name ?(polymorphic_functions = []) ~(generics : Generic_modules.t list) f =
  let pure_name = pure_name ~generics in
  worker_member polymorphic_functions f
    (match Generic_modules.member generics f.id with
    | None ->
        begin match Option.bind f.lexical_owner ~f:(Generic_modules.member generics) with
        | Some (group, _, _) ->
            group.name ^ "." ^ (Qualified_name.of_string (pure_name f)).name
        | None -> pure_name f
        end
    | Some (group, _, stem) -> group.name ^ "." ^ stem)

let body_pure_reference ?(polymorphic_functions = []) ~(generics : Generic_modules.t list)
    f =
  match
    ( enclosing_worker polymorphic_functions f,
      Generic_modules.member generics (Option.value f.lexical_owner ~default:f.id) )
  with
  | None, None -> pure_reference ~generics f
  | _ -> Qualified_name.of_string (body_pure_name ~polymorphic_functions ~generics f)

let body_owner ~(generics : Generic_modules.t list) f =
  match Generic_modules.member generics (Option.value f.lexical_owner ~default:f.id) with
  | None -> None
  | Some (group, application, _) ->
      Some (group, phys_equal application.source group.representative)

let body_module_context ~(module_contexts : Module_context.registry)
    ~(context_for_group : Generic_modules.t -> Module_context.t)
    ~(generics : Generic_modules.t list) f =
  let body_owner = body_owner ~generics in
  match body_owner f with
  | Some (group, _) -> context_for_group group
  | None ->
      let copied_definition =
        List.exists generics ~f:(fun group ->
            Option.exists group.Generic_modules.definition ~f:(fun definition ->
                Declaration_scope.contains_in_input definition.source.template.mod_loc
                  f.loc))
      in
      if copied_definition then module_contexts.root
      else Module_context.for_location module_contexts f.loc

(** Source-only contract analyses use the native type identities of this application. *)
let source_function_projection ~generics (context : Module_context.t) f =
  match context.worker with
  | None -> context.projection
  | Some plan ->
      begin match
        Generic_modules.member generics (Option.value f.lexical_owner ~default:f.id)
      with
      | Some (group, application, _) when phys_equal group plan.group ->
          Generic_proofs.projection ~instance:application.source plan
      | Some _ | None -> context.projection
      end

let body_destination ?(polymorphic_functions = []) ~(generics : Generic_modules.t list)
    ~(module_contexts : Module_context.registry)
    ~(context_for_group : Generic_modules.t -> Module_context.t) f =
  let body_owner = body_owner ~generics in
  let body_module_context =
    body_module_context ~module_contexts ~context_for_group ~generics
  in
  let parent =
    match body_owner f with
    | None -> (body_module_context f).destination
    | Some (group, _) -> Module_context.Worker group
  in
  match enclosing_worker polymorphic_functions f with
  | None -> parent
  | Some worker -> Module_context.Function_worker (worker, parent)

let with_body_names ?(polymorphic_functions = []) ~(funcs : Procedures.func list)
    ~(procedures : (Ident.t * string) list) ~(generics : Generic_modules.t list)
    ~(generic_procedures : (string * string) list) entries =
  let proc_name = proc_name ~procedures in
  let body_proc_name =
    body_proc_name ~polymorphic_functions ~generics ~generic_procedures ~procedures
  in
  let body_owner = body_owner ~generics in
  entries
  @ List.filter_map funcs ~f:(fun f ->
      match body_owner f with
      | (Some (_, true) | None) when not (String.equal (proc_name f) (body_proc_name f))
        ->
          Option.map
            (List.Assoc.find entries (proc_name f) ~equal:String.equal)
            ~f:(fun value -> (body_proc_name f, value))
      | Some _ | None -> None)

let au_plan ~(asset_context : Path.t option -> Module_context.t) (au : Source.proof_au) =
  let asset_worker = asset_worker ~asset_context in
  if Option.is_none au.au_application then asset_worker au.au_scope else None

let au_procedure ~polymorphic_functions ~(procedures : (Ident.t * string) list)
    ~(generics : Generic_modules.t list) ~(generic_procedures : (string * string) list)
    ~(asset_context : Path.t option -> Module_context.t) au f =
  let proc_name = proc_name ~procedures in
  let body_proc_name =
    body_proc_name ~polymorphic_functions ~generics ~generic_procedures ~procedures
  in
  let au_plan = au_plan ~asset_context in
  let plan = au_plan au in
  let groups =
    Option.value_map plan ~default:[] ~f:(fun plan -> [ plan.Generic_proofs.group ])
  in
  match
    applied_function_worker ~generics ~polymorphic_functions ~groups ~canonical:Fn.id f
  with
  | Some worker -> worker.name ^ "." ^ (Qualified_name.of_string (body_proc_name f)).name
  | None -> (
      match (enclosing_worker polymorphic_functions f, plan) with
      | Some _, _ | _, Some _ -> body_proc_name f
      | None, None -> proc_name f)

let au_application_view ~(untyped_scoped_proofs : Proof_bindings.t) (au : Source.proof_au)
    =
  Option.bind au.au_application ~f:(fun (_, template) ->
      List.find untyped_scoped_proofs.applications ~f:(fun view ->
          match view.source.kind with
          | Atomic original ->
              Ident.same original.au_id template
              && Path.same au.au_path (Path.Pdot (view.path, au.au_name))
          | _ -> false))

(** The declarations of [pending] whose layouts are all [available], with those still
    pending. *)
let take_declarations ~available pending =
  let ready, pending =
    List.partition_tf pending ~f:(fun (dependencies, _) ->
        List.for_all dependencies ~f:(fun name ->
            List.mem available name ~equal:String.equal))
  in
  (List.concat_map ready ~f:snd, pending)

let run ?(family_plan = Generic_family_plan.empty) (scopes : Program_scopes.t) :
    (t, error) Result.t =
  let {
    Program_scopes.funcs;
    generic_proof_types;
    generic_proofs;
    generics;
    implementation;
    inventory;
    libraries;
    module_contexts;
    scoped_proofs = untyped_scoped_proofs;
    source = unprojected_source;
    types = source_types;
    _;
  } =
    scopes
  in
  let asset_context =
    Program_scopes.asset_context ~module_contexts:scopes.module_contexts
  in
  let decorate_resource resource =
    let resource = Generic_assets.decorate_resource resource in
    match resource.Source.resource_descriptor.family with
    | None -> resource
    | Some family ->
        let worker =
          Generic_family_plan.asset family_plan resource.resource_backend family.worker
        in
        let resource_descriptor =
          { resource.resource_descriptor with family = Some { family with worker } }
        in
        Generic_assets.decorate_resource { resource with resource_descriptor }
  in
  let source =
    let project_descriptor context backend abstract_member descriptor =
      if List.is_empty context.Module_context.namespace then descriptor
      else
        let descriptor =
          List.fold (Option.value_map abstract_member ~default:[] ~f:fst) ~init:descriptor
            ~f:(fun descriptor parameter ->
              match abstract_member with
              | Some (_, member) ->
                  Datatypes.with_paths descriptor
                    [ Path.Pdot (Path.Pdot (Path.Pident parameter, member), "t") ]
              | None -> descriptor)
        in
        {
          descriptor with
          Datatypes.module_name = backend;
          module_path = Some (String.split backend ~on:'.');
          backend_type =
            Some Qualified_name.{ path = String.split backend ~on:'.'; name = "T" };
        }
    in
    {
      unprojected_source with
      proof_resources =
        List.map unprojected_source.proof_resources ~f:(fun resource ->
            let context = asset_context resource.Source.resource_scope in
            let parameter =
              if resource.resource_abstract then
                List.find context.parameters ~f:(fun parameter ->
                    Option.exists parameter.Generic_proofs.original ~f:(fun original ->
                        Source.resource_has_path resource
                          (Path.Pdot (Path.Pident original, resource.resource_name))))
              else None
            in
            let backend =
              Module_context.member context
                (Option.value_map parameter ~default:resource.resource_backend
                   ~f:(fun parameter ->
                     parameter.generic.parameter ^ "." ^ resource.resource_name))
            in
            let abstract_member =
              Option.map parameter ~f:(fun parameter ->
                  ( Option.to_list parameter.original @ [ parameter.instance.parameter ],
                    resource.resource_name ))
            in
            decorate_resource
              {
                resource with
                resource_backend = backend;
                resource_descriptor =
                  project_descriptor context backend abstract_member
                    resource.resource_descriptor;
                resource_aliases =
                  List.map resource.resource_aliases
                    ~f:(project_descriptor context backend None);
                resource_public =
                  Option.map resource.resource_public ~f:(fun public ->
                      let backend =
                        Module_context.member context public.resource_backend
                      in
                      {
                        public with
                        resource_backend = backend;
                        resource_descriptor =
                          project_descriptor context backend None
                            public.resource_descriptor;
                      });
              });
      proof_fields =
        List.map unprojected_source.proof_fields ~f:(fun field ->
            let context = asset_context field.Source.field_scope in
            {
              field with
              field_backend = Module_context.member context field.field_backend;
            });
    }
  in
  let resource_views resource =
    resource :: Option.to_list resource.Source.resource_public
  in
  let source =
    {
      source with
      proof_fields =
        List.map source.proof_fields ~f:(fun field ->
            if List.is_empty field.Source.field_parameters then field
            else
              {
                field with
                field_family =
                  Some
                    (Generic_family_plan.asset family_plan field.field_backend
                       (Generic_fields.worker field).name);
              });
    }
  in
  let application_context path =
    let application =
      List.find_map generics ~f:(fun group ->
          List.find group.Generic_modules.applications ~f:(fun application ->
              List.mem
                (Generic_proofs.application_paths source inventory application.source)
                path ~equal:Path.same))
    in
    Option.value_map application ~default:(asset_context (Some path))
      ~f:(fun application ->
        Module_context.for_location module_contexts
          application.source.argument.site.item_loc)
  in
  let application_resources =
    Generic_proofs.resource_applications source inventory generic_proofs
    |> List.map ~f:(fun resource ->
        match
          List.find source.proof_resources ~f:(fun view ->
              Option.is_some view.Source.resource_application
              && Path.same view.resource_path resource.Source.resource_path)
        with
        | None -> resource
        | Some view ->
            {
              resource with
              resource_id = view.resource_id;
              resource_application = view.resource_application;
              resource_public =
                Option.map resource.resource_public ~f:(fun public ->
                    Option.value_map view.resource_public ~default:public ~f:(fun view ->
                        { public with resource_id = view.resource_id }));
            })
    |> List.map ~f:(fun resource ->
        let resource = decorate_resource resource in
        let namespace =
          (Qualified_name.of_string resource.Source.resource_backend).path
        in
        let owner =
          match resource.resource_path with
          | Path.Pdot (owner, _) -> owner
          | Pident _ | Papply _ | Pextra_ty _ -> resource.resource_path
        in
        Generic_assets.rebase_resource ~namespace
          ~scope:(application_context owner).namespace resource)
  in
  let all_resources =
    application_resources
    @ List.filter source.proof_resources ~f:(fun r ->
        Option.is_none r.Source.resource_application)
  in
  let all_resource_views = List.concat_map all_resources ~f:resource_views in
  let resource_view = resource_view ~untyped_scoped_proofs in
  let private_ra_types =
    List.filter_map source.proof_types ~f:(fun data ->
        Option.bind (Generic_proofs.model_owner source data) ~f:(fun scope ->
            if Option.is_none scope.Proof_scopes.definition then None
            else
              Option.map (Generic_proofs.owner generic_proofs (Some scope))
                ~f:(fun plan ->
                  let backend = plan.group.name ^ "." ^ data.Datatypes.module_name in
                  ( plan,
                    {
                      data with
                      module_path = Some (String.split backend ~on:'.');
                      backend_type =
                        Some
                          Qualified_name.
                            { path = String.split backend ~on:'.'; name = "T" };
                    } ))))
  in
  let proof_assets scope =
    let environment =
      Option.value_map scope ~default:source.env ~f:(fun scope ->
          Source.annotation_env source scope.Proof_scopes.environment)
    in
    let rebase = Proof_bindings.context_type untyped_scoped_proofs ~environment in
    let private_owner owner =
      match (owner, scope) with
      | None, _ -> true
      | Some owner, Some caller ->
          Option.exists (Proof_scopes.find_owner source.proof_scopes (Some owner))
            ~f:(fun owner ->
              Option.is_some
                (Proof_bindings.drop_prefix owner.namespace caller.Proof_scopes.namespace))
      | Some _, None -> false
    in
    let project owner typ =
      if private_owner owner then typ
      else rebase (Proof_bindings.public_type untyped_scoped_proofs typ)
    in
    let visible entry =
      Option.value_map entry ~default:true
        ~f:(Proof_bindings.visible untyped_scoped_proofs ~scope)
    in
    let resources =
      List.filter_map
        (List.filter source.proof_resources ~f:(fun resource ->
             Option.is_none resource.Source.resource_application))
        ~f:(fun resource ->
          let binding =
            List.find untyped_scoped_proofs.bindings ~f:(fun binding ->
                match binding.kind with
                | Resource actual ->
                    Ident.same actual.resource_id resource.Source.resource_id
                | _ -> false)
          in
          if not (visible binding) then None
          else
            let resource = resource_view ~scope resource in
            let project = project resource.resource_scope in
            Some (Source.map_resource_types resource ~f:project))
    in
    let fields =
      List.filter_map source.proof_fields ~f:(fun field ->
          let binding =
            List.find untyped_scoped_proofs.bindings ~f:(fun binding ->
                match binding.kind with
                | Field actual -> Ident.same actual.field_id field.Source.field_id
                | _ -> false)
          in
          if not (visible binding) then None
          else
            let project = project field.field_scope in
            Some (Source.map_field_types field ~f:project))
    in
    let application_resources =
      List.filter_map application_resources ~f:(fun resource ->
          let view =
            List.find untyped_scoped_proofs.applications ~f:(fun view ->
                Path.same
                  (Path.Pdot (view.Proof_bindings.path, view.source.entry.name.pid_str))
                  resource.Source.resource_path)
          in
          match view with
          | Some view
            when Proof_bindings.application_visible untyped_scoped_proofs ~scope view ->
              Some
                (if Proof_bindings.application_opaque untyped_scoped_proofs ~scope view
                 then Option.value resource.resource_public ~default:resource
                 else resource)
          | Some _ | None -> None)
    in
    let application_fields =
      List.filter_map untyped_scoped_proofs.applications ~f:(fun view ->
          match view.Proof_bindings.source.kind with
          | Field original
            when Proof_bindings.application_visible untyped_scoped_proofs ~scope view ->
              Option.map
                (List.find source.proof_fields ~f:(fun field ->
                     Ident.same field.Source.field_id original.field_id))
                ~f:(fun field ->
                  let prefix = (Qualified_name.of_string view.backend).path in
                  let leaf = (Qualified_name.of_string field.field_backend).name in
                  let field = Source.map_field_types field ~f:view.project_type in
                  {
                    field with
                    field_path = Path.Pdot (view.path, field.field_name);
                    field_backend = String.concat ~sep:"." (prefix @ [ leaf ]);
                    field_family =
                      Option.map field.field_family
                        ~f:(Generic_assets.rebase_worker ~namespace:prefix);
                    field_resource =
                      Option.map field.field_resource ~f:(fun owner ->
                          match
                            Types.get_desc
                              (view.project_type
                                 (Ctype.newconstr (Path.Pdot (owner, "t")) []))
                          with
                          | Tconstr (Path.Pdot (owner, "t"), [], _) -> owner
                          | _ -> owner);
                  })
          | _ -> None)
    in
    (resources @ application_resources, fields @ application_fields)
  in
  let layouts = Result_layouts.plan source_types generics in
  let* types = Result_layouts.concrete layouts source_types in
  let schema binding =
    Option.map (Generic_modules.application_for_binding generics binding)
      ~f:(fun (group, application) ->
        Checked_modules.
          {
            interface = Generic_modules.interface group application;
            members = group.operations;
          })
  in
  let checked_modules =
    Checked_modules.plan ~schema inventory.bindings
    |> List.map ~f:(fun view ->
        if not (Module_inventory.symbolic_binding inventory view.Checked_modules.binding)
        then view
        else
          let namespace =
            List.find_map generics ~f:(fun group ->
                List.find_map group.Generic_modules.applications ~f:(fun application ->
                    Option.some_if
                      (application.source.symbolic
                      && List.exists application.source.parameters ~f:(fun parameter ->
                          Module_inventory.same_binding
                            parameter.Module_inventory.argument view.binding))
                      (Qualified_name.of_string application.name).path))
          in
          match namespace with
          | None -> view
          | Some namespace ->
              { view with name = String.concat ~sep:"." (namespace @ [ view.name ]) })
  in
  let* checked_operations =
    all checked_modules ~f:(fun view ->
        let binding = view.Checked_modules.binding in
        all
          (List.filter binding.Module_inventory.expected.signature_values
             ~f:(fun (_, signature) -> not (higher_order signature)))
          ~f:(fun (member, signature) ->
            (* Translating unifies the operation's type variables: each pass has a copy. *)
            let signature =
              let declaration = signature.Module_inventory.declaration in
              let val_val =
                {
                  declaration.val_val with
                  val_type =
                    (* Only parameters keep their variables' names. *)
                    Ctype.with_level ~level:Btype.generic_level (fun () ->
                        match
                          Ctype.instance_parameterized_type ~keep_names:true
                            [ declaration.val_val.val_type ]
                            declaration.val_val.val_type
                        with
                        | [ typ ], _ -> typ
                        | _, typ -> typ);
                }
              in
              { signature with declaration = { declaration with val_val } }
            in
            let* contract = signature_contract signature in
            let* () =
              match contract with
              | Some c when Option.is_some c.S.continues ->
                  unsupported signature.site.item_loc
                    "A continuation contract in a checked module view"
              | _ -> Ok ()
            in
            let operation_member =
              List.Assoc.find_exn view.members member ~equal:String.equal
            in
            let operation_name = view.name ^ "." ^ operation_member in
            let operation_paths =
              List.map binding.paths ~f:(fun path -> Path.Pdot (path, member))
            in
            let* scheme =
              Polymorphic_functions.discover ~expand:(Datatypes.expand types)
                ~project:(Datatypes.representation_arguments types)
                ~at:signature.site.item_loc signature.declaration.val_val.val_type
            in
            let* () =
              if
                Option.exists contract ~f:(fun c -> c.S.pure)
                && not (List.is_empty scheme.variables)
              then
                unsupported signature.site.item_loc
                  "A polymorphic pure checked module operation"
              else Ok ()
            in
            let operation_worker =
              Option.some_if
                (not (List.is_empty scheme.variables))
                Polymorphic_functions.
                  {
                    id = signature.declaration.val_id;
                    paths = operation_paths;
                    scheme;
                    restriction = None;
                    witness = None;
                    callbacks = [];
                    given_predicates = [];
                    contract_variables =
                      Signature_contract.named_variables
                        signature.declaration.val_val.val_type;
                    carried = Polymorphic_functions.fresh_carried ();
                    carries = false;
                    implicit_defaults = [];
                    parameter_names = [];
                    name =
                      String.concat ~sep:"."
                        ((Qualified_name.of_string operation_name).path
                        @ [ "Poly$" ^ operation_member ]);
                    closure_interface = None;
                    loc = signature.site.item_loc;
                  }
            in
            Ok
              {
                operation_binding = binding;
                operation_signature = signature;
                operation_contract = contract;
                operation_name;
                operation_member;
                operation_paths;
                operation_worker;
              }))
  in
  let checked_operations = List.concat checked_operations in

  (* The data types, and the sequences of specifications, which have no module. *)
  let required_pure =
    List.filter_map funcs ~f:(fun f ->
        Option.some_if
          (List.exists checked_operations ~f:(fun operation ->
               Option.exists operation.operation_contract ~f:(fun c -> c.S.pure)
               && List.mem f.paths
                    (Path.Pdot
                       ( operation.operation_binding.actual_path,
                         operation.operation_signature.declaration.val_name.txt ))
                    ~equal:Path.same))
          f.id)
  in
  let* inferred_pure = pure_functions ~required:required_pure funcs in
  let pure =
    inferred_pure
    @ List.filter funcs ~f:(fun f ->
        let inferred id =
          List.exists inferred_pure ~f:(fun pure -> Ident.same pure.id id)
        in
        (not (inferred f.id))
        && Option.exists (Generic_modules.member generics f.id)
             ~f:(fun (group, _, stem) ->
               List.exists group.applications ~f:(fun application ->
                   List.exists application.source.body_members ~f:(fun (source, id) ->
                       String.equal
                         (List.Assoc.find_exn group.body_members source
                            ~equal:String.equal)
                         stem
                       && inferred id))))
  in
  let is_pure = is_pure ~pure in
  let generic_procedures =
    List.concat_map generics ~f:(fun group ->
        List.map group.body_members ~f:(fun (source, stem) ->
            let id =
              List.Assoc.find_exn group.representative.body_members source
                ~equal:String.equal
            in
            let f = List.find_exn funcs ~f:(fun f -> Ident.same f.id id) in
            ( group.name ^ "." ^ stem,
              if is_pure f then Fresh_names.fresh (stem ^ "_impl") else stem )))
  in
  let procedure_stem = procedure_stem ~generic_procedures in
  let procedures =
    List.map funcs ~f:(fun f ->
        let name =
          match Generic_modules.member generics f.id with
          | None ->
              if is_pure f then Fresh_names.fresh (f.raven_name ^ "_impl")
              else f.raven_name
          | Some (group, application, stem) ->
              application.name ^ "." ^ procedure_stem group stem
        in
        (f.id, name))
  in
  let proc_name = proc_name ~procedures in
  let* polymorphic_functions =
    List.fold_result funcs ~init:[] ~f:(fun discovered f ->
        let* worker =
          let representative =
            match body_owner ~generics f with
            | Some (_, false) -> false
            | Some (_, true) | None -> true
          in
          let outer =
            Option.bind f.lexical_owner ~f:(fun id ->
                List.find funcs ~f:(fun outer -> Ident.same outer.id id))
          in
          let excluded = Option.to_list (Option.map outer ~f:(fun o -> o.scheme_type)) in
          let* scheme =
            Polymorphic_functions.discover ~excluded ~expand:(Datatypes.expand types)
              ~project:(Datatypes.representation_arguments types)
              ~at:f.loc f.scheme_type
          in
          let share_parent =
            List.is_empty scheme.variables && Option.is_some f.source_scheme
          in
          let* callbacks = callbacks_of ?outer types f in
          if
            (not representative)
            || List.is_empty scheme.variables
               && List.is_empty callbacks && not share_parent
          then Ok None
          else
            let* scheme =
              Polymorphic_functions.discover ~additional:(parameter_types f)
                ~expand:(Datatypes.expand types)
                ~project:(Datatypes.representation_arguments types)
                ~at:f.loc f.scheme_type
            in
            let parent =
              Option.bind f.lexical_owner ~f:(fun owner ->
                  List.find discovered ~f:(fun worker ->
                      Ident.same worker.Polymorphic_functions.id owner))
            in
            let scheme =
              match (share_parent, parent) with
              | true, Some parent -> { scheme with variables = parent.scheme.variables }
              | _ -> scheme
            in
            let* restriction =
              match f.source_scheme with
              | None -> Ok None
              | Some source ->
                  let* arguments =
                    Polymorphic_functions.instantiate ~expand:(Datatypes.expand types)
                      ~project:(Datatypes.representation_arguments types)
                      ~at:f.loc source ~declaration:source.typ ~occurrence:f.scheme_type
                  in
                  Ok (Some Polymorphic_functions.{ source; arguments })
            in
            let source_binding =
              Option.is_some f.lexical_owner
              || Option.is_some f.universal
              || List.exists inventory.values ~f:(fun entry ->
                  match entry.Module_inventory.binding.vb_pat.pat_desc with
                  | Tpat_var (id, _, _) -> Ident.same id f.id
                  | _ -> false)
            in
            let* () =
              if source_binding then Ok ()
              else unsupported f.loc "Generalized local functions"
            in
            let context =
              body_module_context ~module_contexts
                ~context_for_group:(Program_scopes.context_for_group ~module_contexts)
                ~generics f
            in
            let proposed =
              String.concat ~sep:"."
                (context.namespace @ [ Fresh_names.fresh ("Poly$" ^ f.raven_name) ])
            in
            let name =
              match (share_parent, parent) with
              | true, Some parent -> parent.Polymorphic_functions.name
              | _ -> proposed
            in
            (* The universal variables of an explicit annotation are bound by locally
               abstract types of their names, which the body's types use. *)
            let* () =
              if
                List.for_all scheme.variables ~f:(fun variable ->
                    match Types.get_desc variable with
                    | Tunivar (Some name) -> (
                        match
                          Env.find_type_by_name (Longident.Lident name) f.body.exp_env
                        with
                        | Pident _, _ -> true
                        | _ -> false
                        | exception Stdlib.Not_found -> false)
                    | Tunivar None -> false
                    | _ -> true)
              then Ok ()
              else
                unsupported f.loc
                  "An explicitly polymorphic annotation without locally abstract types"
            in
            let* witness =
              match f.universal with
              | Some _ -> Ok None
              | None ->
                  Witnesses.parameter types ~at:f.loc ~variables:scheme.variables f.params
            in
            let* contract_variables =
              Procedures.contract_type_variables ~types ~parameters:scheme.variables f
            in
            (* Their names, which the function's type does not give, become those of the
               types they stand for. *)
            let canonical =
              Callback_lifting.canonical_contract_types ~variables:contract_variables
            in
            let callbacks =
              List.map callbacks ~f:(fun (c : Polymorphic_functions.callback) ->
                  { c with callback_contract = canonical c.callback_contract })
            in
            Ok
              (Some
                 Polymorphic_functions.
                   {
                     id = f.id;
                     paths = f.paths;
                     scheme;
                     restriction;
                     witness;
                     callbacks;
                     given_predicates =
                       Option.value_map f.contract ~default:[] ~f:(fun c ->
                           (canonical { S.empty_contract with given = c.S.given }).given);
                     contract_variables;
                     carried = Polymorphic_functions.fresh_carried ();
                     carries = Option.exists f.contract ~f:Callback_lifting.names_carried;
                     implicit_defaults =
                       Option.value_map
                         (Option.bind f.contract ~f:(fun c -> c.S.header))
                         ~default:[]
                         ~f:(fun h ->
                           List.filter_map h.S.hd_implicit ~f:(fun p ->
                               Option.map p.S.implicit_default ~f:(fun d ->
                                   (p.implicit_name.pid_str, d))));
                     parameter_names =
                       List.map f.params ~f:(fun p ->
                           match p.Typedtree.fp_kind with
                           | Tparam_pat { pat_desc = Tpat_var (x, _, _); _ } ->
                               Some (Ident.name x)
                           | _ -> None);
                     name = Generic_family_plan.runtime family_plan f.id name;
                     closure_interface = None;
                     loc = f.loc;
                   })
        in
        Ok
          (Option.value_map worker ~default:discovered ~f:(fun worker ->
               worker :: discovered)))
    |> Result.map ~f:List.rev
  in
  (* Whether [other] comes at or after [f] in the program. Functions applying closures,
     appended to it, call only the producers before them. *)
  let later other f =
    let index id =
      List.findi funcs ~f:(fun _ candidate -> Ident.same candidate.Procedures.id id)
      |> Option.value_map ~default:(-1) ~f:fst
    in
    (not (Closure_specs.is_generated (Ident.name other))) && index other >= index f
  in
  let* () =
    List.fold_result funcs ~init:() ~f:(fun () f ->
        match function_worker polymorphic_functions f with
        | None -> Ok ()
        | Some _ ->
            let references = Program_items.referenced f.body in
            if
              List.exists polymorphic_functions ~f:(fun other ->
                  (not (Ident.same other.id f.id))
                  && (not
                        (List.exists funcs ~f:(fun candidate ->
                             Ident.same candidate.id other.id
                             && Option.is_some candidate.lexical_owner)))
                  && later other.id f.id
                  && List.mem references other.id ~equal:Ident.same)
            then unsupported f.loc "Mutually recursive polymorphic functions"
            else Ok ())
  in
  let runtime_destinations =
    let destinations =
      Module_context.Flat
      :: List.map generics ~f:(fun group -> Module_context.Worker group)
      @ List.filter_map funcs ~f:(fun f ->
          Option.map (function_worker polymorphic_functions f) ~f:(fun _ ->
              body_destination ~polymorphic_functions ~generics ~module_contexts
                ~context_for_group:(Program_scopes.context_for_group ~module_contexts)
                f))
    in
    List.fold destinations ~init:[] ~f:(fun unique destination ->
        if List.exists unique ~f:(Module_context.same_destination destination) then unique
        else destination :: unique)
    |> List.rev
  in
  let with_body_names lifted_argument =
    with_body_names ~polymorphic_functions ~funcs ~procedures ~generics
      ~generic_procedures lifted_argument
  in
  let* procedure_signatures =
    all funcs ~f:(fun f ->
        let raw = Raw_contract.of_contract f.contract in
        let* () =
          if Raw_contract.any raw && is_pure f then
            unsupported f.loc "Raw boundaries of a pure function"
          else Ok ()
        in
        let outputs = ghost_results f in
        let* () =
          match outputs with
          | (id, _) :: _ when is_pure f ->
              unsupported id.pid_loc "Ghost results of a pure function"
          | (id, _) :: _ when not f.manual ->
              unsupported id.pid_loc "Ghost results require a manual function proof"
          | _ -> Ok ()
        in
        let* scheme =
          Polymorphic_functions.discover ~additional:(parameter_types f)
            ~expand:(Datatypes.expand types)
            ~project:(Datatypes.representation_arguments types)
            ~at:f.loc f.scheme_type
        in
        let procedure_parameters =
          Option.value_map (function_worker polymorphic_functions f)
            ~default:scheme.variables ~f:(fun worker ->
              worker.Polymorphic_functions.scheme.variables)
        in
        let* procedure_inputs, procedure_outputs, procedure_variables, _ =
          Procedures.ghost_signature ~types ~parameters:procedure_parameters f
        in
        (* Annotations name the others as OCaml prints the function's type. *)
        let procedure_variables =
          procedure_variables
          @ Procedures.printed_variable_names f.scheme_type procedure_parameters
          |> List.stable_dedup ~compare:(fun (left, _) (right, _) ->
              String.compare left right)
        in
        Ok
          ( proc_name f,
            {
              procedure_parameters;
              procedure_variables;
              procedure_inputs;
              procedure_outputs;
              procedure_implicit_outputs = Procedures.implicit_results f;
              procedure_result = f.body.exp_type;
              procedure_returns_value = raw.result || not (is_unit f.body.exp_type);
              procedure_raw = raw;
              procedure_physical_atomic = Callable_contract.physically_atomic f.contract;
              procedure_pure = is_pure f;
              procedure_logical = None;
              procedure_execution =
                scopes.mutex_execution || Source.visibility_required source;
            } ))
  in
  let* imported_signatures =
    all libraries ~f:(fun library ->
        let* contracts = library_contracts library in
        all contracts ~f:(fun (member, (contract, at)) ->
            let raw = Raw_contract.of_contract (Some contract) in
            let value =
              List.Assoc.find_exn library.signature.signature_values member
                ~equal:String.equal
            in
            let execution =
              Mutex_execution.contract_requires_context
                ?trusted:(Source.mutex_context_path source.env)
                (Source.annotation_env source value.site.environment)
                contract
            in
            (* A result of a type variable is returned even where a call instantiates it
               to unit, as the procedure is generic. *)
            let rec generic_result typ =
              match Types.get_desc typ with
              | Tarrow (_, _, result, _) | Tpoly (result, []) -> generic_result result
              | Tvar _ -> true
              | _ -> false
            in
            if
              not
                (Raw_contract.any raw
                || Callable_contract.physically_atomic (Some contract)
                || contract.pure || execution
                || generic_result value.declaration.val_val.val_type
                || not (List.is_empty contract.callbacks))
            then Ok None
            else
              let path = Path.Pdot (library.Library_modules.library_path, member) in
              let declaration = Env.find_value path source.env in
              let* scheme =
                Polymorphic_functions.discover ~expand:(Datatypes.expand types)
                  ~project:(Datatypes.representation_arguments types)
                  ~at declaration.val_type
              in
              let rec result typ =
                match Types.get_desc typ with
                | Tarrow (_, _, result_type, _) | Tpoly (result_type, []) ->
                    result result_type
                | _ -> typ
              in
              let result = result declaration.val_type in
              Ok
                (Some
                   ( library.library_name ^ "." ^ member,
                     {
                       procedure_parameters = scheme.variables;
                       procedure_variables = [];
                       procedure_inputs = [];
                       procedure_outputs = [];
                       procedure_implicit_outputs = [];
                       procedure_result = result;
                       procedure_returns_value = raw.result || not (is_unit result);
                       procedure_raw = raw;
                       procedure_physical_atomic =
                         Callable_contract.physically_atomic (Some contract);
                       procedure_pure = contract.pure;
                       procedure_logical =
                         Option.some_if
                           (contract.pure && List.is_empty contract.requires)
                           (library_pure_name member);
                       (* A function with callbacks runs them in the caller's thread. *)
                       procedure_execution =
                         execution || not (List.is_empty contract.callbacks);
                     } ))))
  in
  let procedure_signatures =
    procedure_signatures @ List.filter_opt (List.concat imported_signatures)
  in
  let checked_signatures =
    List.filter_map checked_operations ~f:(fun operation ->
        let raw = Raw_contract.of_contract operation.operation_contract in
        if
          not
            (Raw_contract.any raw
            || Callable_contract.physically_atomic operation.operation_contract
            || Option.exists operation.operation_contract ~f:(fun c -> c.S.pure))
        then None
        else
          let scheme =
            Option.map operation.operation_worker ~f:(fun worker ->
                worker.Polymorphic_functions.scheme)
          in
          let typ =
            Option.value_map scheme
              ~default:operation.operation_signature.declaration.val_val.val_type
              ~f:(fun scheme -> scheme.Polymorphic_functions.typ)
          in
          let rec result typ =
            match Types.get_desc typ with
            | Tarrow (_, _, result_type, _) | Tpoly (result_type, []) ->
                result result_type
            | _ -> typ
          in
          let result = result typ in
          Some
            ( operation.operation_name,
              {
                procedure_parameters =
                  Option.value_map scheme ~default:[] ~f:(fun scheme -> scheme.variables);
                procedure_variables = [];
                procedure_inputs = [];
                procedure_outputs = [];
                procedure_implicit_outputs = [];
                procedure_result = result;
                procedure_returns_value = raw.result || not (is_unit result);
                procedure_raw = raw;
                procedure_physical_atomic =
                  Callable_contract.physically_atomic operation.operation_contract;
                procedure_pure =
                  Option.exists operation.operation_contract ~f:(fun c -> c.S.pure);
                procedure_logical = None;
                procedure_execution =
                  (not
                     (Option.exists operation.operation_contract ~f:(fun c -> c.S.pure)))
                  && (scopes.mutex_execution || Source.visibility_required source);
              } ))
  in
  let procedure_signatures = procedure_signatures @ checked_signatures in
  let procedure_signatures = with_body_names procedure_signatures in
  let au_plan = au_plan ~asset_context in
  let au_procedure =
    au_procedure ~polymorphic_functions ~procedures ~generics ~generic_procedures
      ~asset_context
  in
  let applied_facade_operation application ~matches ~operation =
    let ( let* ) value f = Option.bind value ~f in
    let* identity, template = application in
    let* binding =
      List.find untyped_scoped_proofs.bindings ~f:(fun binding ->
          matches template binding.Proof_bindings.kind)
    in
    let* plan = Generic_proofs.owner generic_proofs (Some binding.entry.scope) in
    let* operation = operation binding.kind in
    let* application =
      List.find plan.group.applications ~f:(fun application ->
          Path.same application.source.identity identity)
    in
    let* id = Generic_proofs.function_id plan ~instance:application.source operation in
    List.find funcs ~f:(fun f -> Ident.same f.id id)
  in
  let applied_atomic_operation (au : Source.proof_au) =
    applied_facade_operation au.au_application
      ~matches:(fun template -> function
        | Atomic original -> Ident.same original.au_id template | _ -> false)
      ~operation:(function
        | Atomic original -> Some original.au_operation_path | _ -> None)
  in
  let* atomic_operations =
    all source.proof_aus ~f:(fun (au : Source.proof_au) ->
        let operation =
          match au_plan au with
          | None ->
              Option.first_some
                (Option.first_some
                   (List.find funcs ~f:(fun f ->
                        List.mem f.paths au.au_operation_path ~equal:Path.same))
                   (List.find_map scopes.specialized ~f:(fun specialized ->
                        Option.some_if
                          (List.mem specialized.Specializations.original.paths
                             au.au_operation_path ~equal:Path.same)
                          specialized.universal)))
                (applied_atomic_operation au)
          | Some plan ->
              Option.bind (Generic_proofs.function_id plan au.au_operation_path)
                ~f:(fun id -> List.find funcs ~f:(fun f -> Ident.same f.id id))
        in
        match operation with
        | None ->
            error au.au_at "An AU facade must name a procedure in this implementation"
        | Some f when not (Option.exists f.contract ~f:(fun c -> c.atomic)) ->
            error au.au_at "An AU facade requires a logically atomic contract"
        | Some f -> Ok (au, f))
  in
  let* token_types =
    all atomic_operations ~f:(fun (au, f) ->
        let data =
          Datatypes.with_paths
            (Datatypes.atomic_token ~path:au.Source.au_token_path
               ~procedure:(au_procedure au f) ~at:au.au_at
               ~context:
                 (Execution_contract.context_layout ~mutex:scopes.mutex_execution
                    ~visibility:(Source.visibility_required source))
               ())
            au.au_token_paths
        in
        let groups =
          Option.value_map (au_plan au) ~default:[] ~f:(fun plan ->
              [ plan.Generic_proofs.group ])
        in
        match
          applied_function_worker ~generics ~polymorphic_functions ~groups
            ~canonical:Fn.id f
        with
        | None -> Ok { data with parameters = au.au_parameters }
        | Some worker ->
            let* argument_projection =
              Specializations.argument_projection ~types ~at:f.loc scopes.specialized
                worker
            in
            let scope =
              match (au.au_application, Generic_modules.member generics f.id) with
              | Some _, Some (_, application, _) ->
                  (Module_context.for_location module_contexts
                     application.source.argument.site.item_loc)
                    .namespace
              | Some _, None | None, _ -> (Qualified_name.of_string worker.name).path
            in
            let member = "Token$" ^ au.au_name in
            Ok
              {
                data with
                parameters = au.au_parameters;
                mathematical = true;
                family =
                  Some
                    {
                      Datatypes.worker = worker.name;
                      member;
                      dictionary = "Values$" ^ member;
                      scope;
                      argument_projection;
                    };
              })
  in
  let dependent_generic_models =
    List.concat_map generic_proofs ~f:(fun plan ->
        List.filter_map (Generic_proofs.models source plan) ~f:(fun data ->
            Option.some_if
              (Generic_models.dependent (token_types @ types) data)
              ( plan,
                Generic_models.decorate family_plan
                  (Generic_proofs.model_descriptor data
                     ~owner:(String.split plan.group.name ~on:'.')) )))
  in
  let generic_model_representation plan data =
    List.find_map dependent_generic_models ~f:(fun (owner, representation) ->
        Option.some_if
          (phys_equal owner plan
          && Poly.equal representation.Datatypes.at data.Datatypes.at)
          representation)
  in
  let generic_models =
    Generic_proofs.model_types ~representation:generic_model_representation source
      inventory generic_proofs
  in
  let generic_model data =
    List.exists generic_proofs ~f:(fun plan ->
        List.exists (Generic_proofs.models source plan) ~f:(fun model ->
            Poly.equal model.Datatypes.at data.Datatypes.at))
  in
  let private_ra_type data =
    List.exists private_ra_types ~f:(fun (_, owned) ->
        Poly.equal data.Datatypes.at owned.Datatypes.at)
  in
  let data_types =
    List.filter types ~f:(fun data ->
        (not (generic_model data)) && not (private_ra_type data))
  in
  let resource_types =
    List.concat_map all_resource_views ~f:(fun r ->
        r.Source.resource_descriptor :: r.resource_aliases)
  in
  let* generic_runtime_types =
    all generic_proofs ~f:(fun plan ->
        let* layouts =
          Result_layouts.symbolic layouts plan.Generic_proofs.group
            ~owner:(String.split plan.group.name ~on:'.' @ [ "Layout" ])
        in
        Ok
          (List.filter_map (Generic_proofs.runtime_types plan) ~f:(fun declaration ->
               let witness = Datatypes.is_witness_declaration declaration in
               let descriptor =
                 if witness then
                   Option.bind
                     (Generic_proofs.matching_type declaration
                        plan.group.representative.declarations) ~f:(fun actual ->
                       Option.first_some
                         (Datatypes.find types (Path.Pident actual.typ_id))
                         (Datatypes.find types
                            (Path.Pdot
                               (plan.group.representative.identity, actual.typ_name.txt))))
                 else
                   List.find layouts ~f:(fun descriptor ->
                       Option.exists descriptor.Datatypes.id ~f:(fun id ->
                           String.equal (Ident.name id) declaration.Typedtree.typ_name.txt)
                       && Poly.equal descriptor.at declaration.typ_loc)
               in
               Option.map descriptor ~f:(fun descriptor ->
                   {
                     descriptor with
                     id = Some declaration.typ_id;
                     paths =
                       (if witness then
                          Option.to_list
                            (Option.map plan.scope.owner ~f:(fun owner ->
                                 Path.Pdot (owner, declaration.typ_name.txt)))
                        else []);
                     library = None;
                   }))))
    |> Result.map ~f:List.concat
  in
  let types =
    generic_runtime_types
    @ List.map private_ra_types ~f:snd
    @ generic_models @ generic_proof_types @ types @ resource_types @ token_types
    @ source.logical_types
    @ match source.sequence with Pident id -> [ Datatypes.sequence id ] | _ -> []
  in
  let dependent_models =
    List.filter data_types ~f:(Generic_models.dependent types)
    |> List.map ~f:(Generic_models.decorate family_plan)
  in
  let types =
    dependent_models
    @ List.filter types ~f:(fun data ->
        not
          (List.exists dependent_models ~f:(fun model ->
               String.equal (Generic_models.name model) (Generic_models.name data))))
  in
  let frozen_fields =
    Frozen_fields.plan ~source ~inventory:scopes.inventory ~types ~layouts
  in
  let* frozen_parameters =
    Frozen_parameters.plan ~fields:frozen_fields ~inventory:scopes.inventory ~types
      generics
  in
  let data_types =
    List.filter data_types ~f:(fun data ->
        not
          (List.exists dependent_models ~f:(fun model ->
               String.equal (Generic_models.name model) (Generic_models.name data))))
  in
  let* generic_model_workers =
    all
      (List.map dependent_generic_models ~f:snd @ dependent_models)
      ~f:(Generic_models.members types)
  in
  (* Each data type's module, given the ones declared before it; a record type that is a
     reference has fields instead. *)
  let* modules =
    all
      (List.filter_mapi data_types ~f:(fun i (d : Datatypes.t) ->
           Option.some_if
             (Datatypes.needs_module d && not (Result_layouts.contains layouts d))
             (List.take data_types i, d)))
      ~f:(fun (before, d) ->
        let* member =
          Datatypes.member
            (generic_proof_types @ generic_models @ before @ resource_types @ token_types
           @ source.logical_types)
            d
        in
        Ok (d.Datatypes.module_name, member))
  in
  let proof_module path ~at =
    match Generic_assets.find_resource all_resources path with
    | Some resource -> Ok resource
    | None -> error at "The proof module argument has no translated declaration"
  in
  let rec depends_on_definition seen resource =
    if Option.is_some resource.Source.resource_application then false
    else if List.mem seen resource.resource_id ~equal:Ident.same then false
    else if resource.resource_definition then true
    else
      let seen = resource.resource_id :: seen in
      let dependency path =
        List.exists source.proof_resources ~f:(fun argument ->
            (Path.same path argument.resource_path
            || Path.same path (Path.Pident argument.resource_id))
            && depends_on_definition seen argument)
      in
      Option.exists resource.resource_alias_of ~f:dependency
      || List.exists resource.resource_arguments ~f:(function
        | Source.Type_argument _ -> false
        | Module_argument path -> dependency path)
  in
  let deferred_resources =
    List.filter source.proof_resources ~f:(fun resource ->
        Option.is_none resource.Source.resource_application
        && Module_context.emits_owner module_contexts ~destination:Module_context.Flat
             resource.resource_scope
        && depends_on_definition [] resource)
  in
  let* resource_members =
    all
      (List.filter source.proof_resources ~f:(fun resource ->
           (not resource.Source.resource_abstract)
           && Option.is_none resource.resource_application))
      ~f:(fun resource ->
        let at = resource.Source.resource_at in
        let l = loc at in
        let worker = Generic_assets.resource_worker resource in
        let local_resources =
          List.filter all_resources ~f:(fun candidate ->
              Option.is_none candidate.Source.resource_application
              && Option.equal Path.same candidate.resource_scope resource.resource_scope)
        in
        let types = Generic_assets.types local_resources types in
        let types =
          Option.value_map worker ~default:types ~f:(fun worker ->
              Generic_parameters.types worker types)
        in
        let native_target target =
          let target =
            Generic_assets.local_resource ~scope:resource.resource_scope all_resources
              target
          in
          match
            Generic_assets.native_module types target resource.resource_parameters
          with
          | Some target -> Ok target
          | None -> error at "The resource family arguments are not bound in this context"
        in
        (* Applied or aliased families must precede this worker's functor. *)
        let family_uses (worker : Generic_parameters.t) resource =
          let paths =
            if resource.Source.resource_definition then []
            else
              Option.to_list resource.resource_alias_of
              @ List.filter_map resource.resource_arguments ~f:(function
                | Source.Module_argument path -> Some path
                | Type_argument _ -> None)
          in
          let use path =
            let* target = proof_module path ~at in
            let target =
              Generic_assets.local_resource ~scope:resource.resource_scope all_resources
                target
            in
            Ok
              (Option.map
                 (Datatypes.family_instance types target.resource_descriptor
                    resource.resource_parameters) ~f:(fun instance ->
                   {
                     Worker_groups.namespace = String.split worker.name ~on:'.';
                     target = instance.Datatypes.family_worker;
                     arguments = Some instance.family_arguments;
                   }))
          in
          let* uses = all paths ~f:use in
          Ok (List.filter_opt uses)
        in
        let* member =
          match (resource.resource_definition, resource.resource_alias_of) with
          | true, _ ->
              let* backend =
                match implementation resource with
                | Some backend -> Ok backend
                | None -> error at "Missing resource algebra implementation"
              in
              let interface =
                qualified_name ~loc:l (Generic_assets.interface_name resource)
              in
              Ok
                (R.Member.alias ~loc:l ~typ:interface
                   ~sealed:(not (Generic_assets.transparent_protected_resource resource))
                   (ident ~loc:l (Qualified_name.of_string resource.resource_backend).name)
                   (qualified_name ~loc:l backend))
          | false, Some path ->
              let* target = proof_module path ~at in
              let* target = native_target target in
              Ok
                (R.Member.alias ~loc:l
                   (ident ~loc:l (Qualified_name.of_string resource.resource_backend).name)
                   (qualified_name ~loc:l target))
          | false, None ->
              let* arguments =
                all resource.resource_arguments ~f:(function
                  | Source.Type_argument typ -> Datatypes.typ types ~at typ
                  | Module_argument path ->
                      let* argument = proof_module path ~at in
                      let* argument = native_target argument in
                      Ok (R.Type.named ~loc:l (qualified_name ~loc:l argument) []))
              in
              let library =
                qualified_name ~loc:l (String.concat ~sep:"." resource.resource_functor)
              in
              Ok
                (R.Member.instance ~loc:l ~def:(library, arguments)
                   (ident ~loc:l (Qualified_name.of_string resource.resource_backend).name)
                   library)
        in
        match worker with
        | None -> Ok (`Ordinary (resource.resource_backend, member))
        | Some worker ->
            let* uses = family_uses worker resource in
            let value_dictionary name carrier =
              Prelude.value_dictionary ~loc:l ~name ~carrier
                ~unrestricted:(R.Expr.bool ~loc:l true) ~body:(R.Expr.bool ~loc:l true)
            in
            let carrier =
              R.Type.named ~loc:l (qualified_name ~loc:l (worker.member ^ ".T")) []
            in
            let dictionary =
              value_dictionary (Generic_assets.dictionary_name resource "t") carrier
            in
            let* aliases =
              all resource.resource_aliases ~f:(fun alias ->
                  let alias_name = Generic_assets.alias_name alias in
                  let member = Generic_assets.alias_member resource alias_name in
                  let* carrier =
                    match alias.Datatypes.alias with
                    | Some typ -> Datatypes.typ types ~at typ
                    | None -> error at "A resource family type alias has no definition"
                  in
                  Ok
                    [
                      R.Member.type_ ~loc:l (ident ~loc:l member) (Some carrier);
                      value_dictionary
                        (Generic_assets.dictionary_name resource alias_name)
                        carrier;
                    ])
            in
            Ok (`Generic ((worker, member :: dictionary :: List.concat aliases), uses)))
  in
  let native_resource_members =
    List.filter_map resource_members ~f:(function
      | `Ordinary member -> Some member
      | `Generic _ -> None)
  in
  let generic_resource_workers, generic_resource_uses =
    List.filter_map resource_members ~f:(function
      | `Generic worker -> Some worker
      | `Ordinary _ -> None)
    |> List.unzip
  in
  let generic_resource_uses = List.concat generic_resource_uses in
  let imported_resource_members =
    List.filter_map source.proof_resources ~f:(fun resource ->
        if
          resource.Source.resource_abstract
          && Option.is_none resource.resource_scope
          && Option.is_none resource.resource_application
        then
          let l = loc resource.resource_at in
          Some
            (R.Member.free
               (R.Member.instance ~loc:l
                  (ident ~loc:l resource.resource_backend)
                  (qualified_name ~loc:l
                     (String.concat ~sep:"." resource.resource_functor))))
        else None)
  in
  let public_resource_members =
    List.filter_map
      (List.filter source.proof_resources ~f:(fun resource ->
           Option.is_none resource.Source.resource_application))
      ~f:(fun resource ->
        Option.map resource.Source.resource_public ~f:(fun public ->
            let l = loc public.resource_at in
            ( resource,
              R.Member.alias ~loc:l
                ~typ:
                  (qualified_name ~loc:l (String.concat ~sep:"." public.resource_functor))
                (ident ~loc:l (Qualified_name.of_string public.resource_backend).name)
                (qualified_name ~loc:l resource.resource_backend) )))
  in
  let proof_module_names =
    List.map source.proof_types ~f:(fun data -> data.Datatypes.module_name)
  in
  let runtime_modules =
    List.filter_map modules ~f:(fun (name, member) ->
        Option.some_if (not (List.mem proof_module_names name ~equal:String.equal)) member)
  in
  let proof_modules =
    List.filter_map source.proof_scopes.declarations ~f:(fun entry ->
        match entry.Proof_scopes.declaration with
        | S.Proof_type _ ->
            Option.bind
              (List.find source.proof_types ~f:(fun data ->
                   Poly.equal data.Datatypes.at entry.name.pid_loc))
              ~f:(fun data ->
                List.Assoc.find modules data.module_name ~equal:String.equal)
        | Proof_resource _ ->
            Option.bind
              (List.find source.proof_resources ~f:(fun resource ->
                   Poly.equal resource.Source.resource_at entry.name.pid_loc
                   && Module_context.emits_owner module_contexts
                        ~destination:Module_context.Flat resource.resource_scope
                   && not (depends_on_definition [] resource)))
              ~f:(fun resource ->
                List.Assoc.find native_resource_members resource.resource_backend
                  ~equal:String.equal)
        | _ -> None)
  in
  let deferred_native_resource_members =
    List.filter_map deferred_resources ~f:(fun resource ->
        List.Assoc.find native_resource_members resource.resource_backend
          ~equal:String.equal)
  in
  let rec resource_dependencies seen resource =
    let application =
      List.find_map generics ~f:(fun group ->
          List.find_map group.Generic_modules.applications ~f:(fun application ->
              Option.some_if
                (List.is_prefix
                   (String.split resource.Source.resource_backend ~on:'.')
                   ~prefix:[ application.name ] ~equal:String.equal)
                application.name))
    in
    if Option.is_some application then Ok (Option.to_list application)
    else if List.mem seen resource.Source.resource_id ~equal:Ident.same then Ok []
    else
      let* aliases =
        match resource.resource_alias_of with
        | None -> Ok []
        | Some path ->
            let* target = proof_module path ~at:resource.resource_at in
            resource_dependencies (resource.resource_id :: seen) target
      in
      let* dependencies =
        all resource.resource_arguments ~f:(function
          | Source.Type_argument typ ->
              Ok
                (Result_layouts.type_dependencies
                   ~additional:(Generic_proofs.layout_dependencies generic_proofs)
                   layouts types typ)
          | Module_argument path ->
              let* argument = proof_module path ~at:resource.resource_at in
              resource_dependencies (resource.resource_id :: seen) argument)
      in
      Ok (aliases @ List.concat dependencies)
  in
  let* module_declarations =
    all (runtime_modules @ proof_modules) ~f:(fun member ->
        let* dependencies =
          match
            List.find modules ~f:(fun (_, candidate) -> phys_equal member candidate)
          with
          | Some (source_name, _) ->
              let data =
                List.find_exn data_types ~f:(fun d ->
                    String.equal d.Datatypes.module_name source_name)
              in
              Ok
                (Result_layouts.dependencies
                   ~additional:(Generic_proofs.layout_dependencies generic_proofs)
                   layouts types data)
          | None ->
              let resource_name =
                fst
                  (List.find_exn native_resource_members ~f:(fun (_, candidate) ->
                       phys_equal member candidate))
              in
              let resource =
                List.find_exn source.proof_resources ~f:(fun r ->
                    String.equal r.Source.resource_backend resource_name)
              in
              resource_dependencies [] resource
        in
        Ok (dependencies, [ member ]))
  in
  let* field_declarations =
    all
      (List.filter types ~f:(fun d ->
           (not (Result_layouts.contains layouts d))
           && not (List.mem generic_runtime_types d ~equal:phys_equal)))
      ~f:(fun d ->
        let* fields = Datatypes.fields ~declarations:[ d ] types in
        Ok
          ( Result_layouts.dependencies
              ~additional:(Generic_proofs.layout_dependencies generic_proofs)
              layouts types d,
            fields ))
  in
  let modules, pending_declarations =
    take_declarations ~available:[] module_declarations
  in
  let fields, pending_fields = take_declarations ~available:[] field_declarations in
  let functions =
    Path_bindings.of_list
      (List.concat_map funcs ~f:(fun f ->
           List.map f.paths ~f:(fun path -> (path, proc_name f)))
      @ List.concat_map checked_operations ~f:(fun operation ->
          List.map operation.operation_paths ~f:(fun path ->
              (path, operation.operation_name))))
  in
  let lifted =
    List.concat_map funcs ~f:(fun f ->
        if List.is_empty f.prefix && List.is_empty f.captured && Option.is_none f.role
        then []
        else
          let metadata = (f.prefix_count, f.captured, f.role) in
          (proc_name f, metadata)
          ::
          (if is_pure f then
             [
               (pure_name ~generics f, metadata);
               (body_pure_name ~polymorphic_functions ~generics f, metadata);
             ]
           else []))
  in
  let lifted = with_body_names lifted in
  let ocaml_env = source.env in
  (* The predicates' signatures first, for their bodies and the contracts to use. *)
  let* predicates = predicates source inventory in
  let* () = check_scoped_resources ~types source inventory untyped_scoped_proofs in
  let* applications =
    all untyped_scoped_proofs.applications ~f:(fun view ->
        let formal =
          List.find_map (List.rev view.constraints) ~f:(fun constraint_ ->
              List.Assoc.find constraint_.Module_inventory.signature.signature_resources
                view.source.entry.name.pid_str ~equal:String.equal
              |> Option.map ~f:(fun formal -> (constraint_, formal)))
        in
        match (formal, view.source.kind) with
        | Some (constraint_, formal), Predicate _ ->
            let environment =
              Source.annotation_env source formal.Module_inventory.site.environment
            in
            let* raw =
              Proof_bindings.parameter_types environment formal.declaration.pred_params
            in
            let projection =
              Proof_bindings.signature_type_projection Subst.identity view.path
                constraint_.signature
            in
            Ok
              {
                view with
                types =
                  Compiler_types.map_group raw ~f:(fun typ ->
                      view.project_type
                        (Subst.type_expr projection
                           (Subst.type_expr formal.substitution typ)));
              }
        | _ -> Ok view)
  in
  let scoped_proofs =
    Proof_bindings.with_applications untyped_scoped_proofs applications
  in
  let* scoped_predicates =
    all (List.filter_map scoped_proofs.bindings ~f:scoped_predicate)
      ~f:(fun ((_, p, _, ts) as declaration) ->
        let* _ = implicit_parameters p in
        Ok declaration)
  in
  let* scoped_inputs =
    all scoped_predicates ~f:(fun (_, p, _, ts) ->
        let* implicit = implicit_parameters p in
        Ok (p.pred_name.pid_str, List.length ts - implicit))
  in
  let predicates = predicates @ scoped_predicates in
  let* generic_predicates =
    all predicates ~f:(fun (at, predicate, definition, parameters) ->
        let key = predicate.S.pred_name.pid_str in
        let context =
          Program_scopes.declaration_context ~module_contexts
            ~unapplied_proofs:scopes.unapplied_proofs key
        in
        let* implicit = implicit_parameters predicate in
        let* worker =
          Generic_predicates.discover ~expand:(Datatypes.expand types)
            ~project:(Datatypes.representation_arguments types)
            ~key ~name:key ~at
            ~explicit:(List.length parameters - implicit)
            parameters
        in
        if List.is_empty worker.variables then Ok None
        else
          match definition with
          | (Body _ | Abstract) as definition ->
              let body = match definition with Body body -> Some body | _ -> None in
              let environment = Source.annotation_env source context.scope.environment in
              let* () =
                if
                  List.exists
                    (Option.value_map body ~default:[] ~f:(term_references []))
                    ~f:(fun q ->
                      Option.exists (Source.value_path environment q) ~f:(fun path ->
                          List.exists polymorphic_functions ~f:(fun function_ ->
                              List.exists function_.paths ~f:(Path.same path))))
                then
                  unsupported at "A source polymorphic function in a predicate definition"
                else Ok ()
              in
              let name =
                String.concat ~sep:"."
                  (context.namespace
                  @ [
                      Fresh_names.fresh
                        ("PolyPredicate$" ^ (Qualified_name.of_string key).name);
                    ])
              in
              Ok
                (Some
                   { worker with name = Generic_family_plan.proof family_plan key name })
          | Direct_invariant _ | Invariant _ ->
              let* () =
                match definition with
                | Invariant { field_types; _ } ->
                    if
                      List.for_all field_types ~f:(fun typ ->
                          List.for_all (Polymorphic_functions.all_variables typ)
                            ~f:(fun variable ->
                              List.mem worker.variables variable ~equal:Types.eq_type))
                    then Ok ()
                    else
                      unsupported at
                        "A state type parameter not determined by the invariant \
                         parameters"
                | Abstract | Body _ | Direct_invariant _ | View _ -> Ok ()
              in
              let name =
                String.concat ~sep:"."
                  (context.namespace
                  @ [
                      Fresh_names.fresh
                        ("PolyInvariant$" ^ (Qualified_name.of_string key).name);
                    ])
              in
              Ok
                (Some
                   { worker with name = Generic_family_plan.proof family_plan key name })
          | View _ -> Ok None)
  in
  let generic_predicates = List.filter_opt generic_predicates in
  let* generic_predicates =
    all generic_predicates ~f:(fun worker ->
        let resource =
          Option.bind
            (List.find scoped_proofs.bindings ~f:(fun binding ->
                 String.equal binding.Proof_bindings.backend worker.Generic_parameters.key))
            ~f:(fun binding ->
              Option.bind (Program_scopes.definition_resource ~source binding.entry.scope)
                ~f:(fun resource ->
                  Option.map
                    (List.find resource.Source.resource_operations
                       ~f:(fun (name, _, _, _) ->
                         String.equal name binding.entry.name.pid_str))
                    ~f:(fun operation -> (resource, operation))))
        in
        match resource with
        | Some (resource, (_, _, inputs, _))
          when Generic_assets.transparent_protected_resource resource
               && not (List.is_empty resource.resource_parameters) ->
            let* arguments =
              Generic_parameters.instantiate ~environment:resource.resource_environment
                ~opaque:(Datatypes.is_opaque types) ~expand:(Datatypes.expand types)
                ~project:(Datatypes.representation_arguments types)
                ~at:resource.resource_at worker
                (List.map inputs ~f:Option.some)
            in
            let correspondence = List.zip_exn worker.variables arguments in
            let* variables =
              all resource.resource_parameters ~f:(fun parameter ->
                  Report.expect ~at:resource.resource_at
                    "A predicate type parameter for each protected resource family \
                     parameter"
                    (List.find_map correspondence ~f:(fun (variable, argument) ->
                         Option.some_if (Types.eq_type argument parameter) variable)))
            in
            Ok { worker with variables }
        | _ -> Ok worker)
  in
  let scope_of =
    Program_scopes.declaration_scope ~unapplied_proofs:scopes.unapplied_proofs
  in
  let* predicates, generic_views =
    List.map predicates
      ~f:(fun ((at, predicate, definition, parameters) as declaration) ->
        match definition with
        | View { value } ->
            let environment =
              Program_scopes.declaration_environment ~source
                ~unapplied_proofs:scopes.unapplied_proofs predicate.S.pred_name.pid_str
            in
            begin match
              view_owners ~scope_of ~environment predicates (predicate, value, parameters)
            with
            | [ owner ] ->
                let _, _, _, inputs =
                  List.find_exn predicates ~f:(fun (_, p, _, _) ->
                      String.equal p.S.pred_name.pid_str owner)
                in
                let* scheme =
                  Generic_parameters.discover ~expand:(Datatypes.expand types)
                    ~project:(Datatypes.representation_arguments types)
                    ~key:predicate.pred_name.pid_str ~name:predicate.pred_name.pid_str ~at
                    ~explicit:(List.length inputs) parameters
                in
                let* arguments =
                  Generic_parameters.instantiate ~environment
                    ~opaque:(Datatypes.is_opaque types) ~expand:(Datatypes.expand types)
                    ~project:(Datatypes.representation_arguments types)
                    ~at scheme
                    (List.map inputs ~f:Option.some @ [ None ])
                in
                let parameters = Generic_parameters.parameter_types scheme arguments in
                let generic =
                  Option.map (Generic_parameters.find generic_predicates owner)
                    ~f:(fun worker ->
                      {
                        worker with
                        key = predicate.pred_name.pid_str;
                        member =
                          (Qualified_name.of_string predicate.pred_name.pid_str).name;
                        parameters;
                        explicit = List.length inputs;
                      })
                in
                Ok ((at, predicate, definition, parameters), generic)
            | [] -> error at "No stateful invariant matches this view"
            | _ ->
                error at
                  "Several stateful invariants match this view: use distinct state \
                   binders"
            end
        | Abstract | Body _ | Direct_invariant _ | Invariant _ -> Ok (declaration, None))
    |> Result.all |> Result.map ~f:List.unzip
  in
  let generic_predicates = generic_predicates @ List.filter_opt generic_views in
  (* The abstract predicates of the libraries, by their qualified names, as [Cell.holds],
     whose parameters' types are the library's own where it declares them. *)
  let* library_preds =
    all libraries ~f:(fun (lib : Library_modules.t) ->
        all lib.signature.signature_resources ~f:(fun (_, resource) ->
            let p = resource.Module_inventory.declaration in
            let at = p.S.pred_name.pid_loc in
            let environment = Source.annotation_env source resource.site.environment in
            let* types =
              Source.ocaml_types environment ~at (List.map p.pred_params ~f:snd)
            in
            let types =
              Compiler_types.map_group types
                ~f:(Library_modules.resource_type lib resource)
            in
            Ok (lib, p, types)))
  in
  let library_preds = List.concat library_preds in
  let* imported_predicates =
    all library_preds ~f:(fun (lib, predicate, parameters) ->
        let key = lib.Library_modules.source_name ^ "." ^ predicate.S.pred_name.pid_str in
        let* implicit = implicit_parameters predicate in
        let* worker =
          Generic_predicates.discover ~expand:(Datatypes.expand types)
            ~project:(Datatypes.representation_arguments types)
            ~key ~name:key ~at:predicate.pred_name.pid_loc
            ~explicit:(List.length parameters - implicit)
            parameters
        in
        if List.is_empty worker.variables then Ok None
        else
          Ok
            (Some
               {
                 worker with
                 name =
                   lib.library_name ^ "."
                   ^ Fresh_names.fresh ("PolyPredicate$" ^ predicate.pred_name.pid_str);
               }))
  in
  let generic_predicates = generic_predicates @ List.filter_opt imported_predicates in
  let project_predicate_applications generic_predicates applications =
    all applications ~f:(fun view ->
        match
          Generic_parameters.find generic_predicates view.Proof_bindings.source.backend
        with
        | None -> Ok None
        | Some worker ->
            let parameters =
              Compiler_types.map_group worker.parameters ~f:view.project_type
            in
            let* worker =
              Generic_parameters.rebind ~expand:(Datatypes.expand types)
                ~project:(Datatypes.representation_arguments types)
                ~at:view.source.entry.name.pid_loc worker parameters
            in
            let name =
              String.concat ~sep:"."
                ((Qualified_name.of_string view.backend).path
                @ [ (Qualified_name.of_string worker.name).name ])
            in
            Ok (Some { worker with key = view.key; name }))
  in
  let needs_task_context = not (List.is_empty source.proof_tasks) in
  let* task_application_predicates =
    if not needs_task_context then Ok []
    else
      project_predicate_applications generic_predicates
        (List.filter scoped_proofs.applications ~f:(fun view ->
             match view.Proof_bindings.source.kind with Predicate _ -> true | _ -> false))
  in
  let task_generic_predicates =
    generic_predicates @ List.filter_opt task_application_predicates
  in
  let* task_imported_pure =
    if not needs_task_context then Ok []
    else
      all libraries ~f:(fun library ->
          let* contracts = library_contracts library in
          Ok
            (List.filter_map contracts ~f:(fun (name, (contract, _)) ->
                 Option.some_if contract.S.pure
                   ( Path.Pdot (library.library_path, name),
                     Qualified_name.of_string
                       (library.library_name ^ "." ^ library_pure_name name) ))))
      |> Result.map ~f:List.concat
  in
  let task_runtime_functions =
    Path_bindings.of_list
      (task_imported_pure
      @ List.concat_map pure ~f:(fun f ->
          List.filter_map f.paths ~f:(fun path ->
              match path with
              | Path.Pdot _ when not (List.is_empty f.signature_sites) -> None
              | _ -> Some (path, pure_reference ~generics f))))
  in
  let* tasks =
    let application_view (task : Source.proof_task) =
      Option.bind task.task_application ~f:(fun (_, template) ->
          List.find untyped_scoped_proofs.applications ~f:(fun view ->
              match view.source.kind with
              | Task original ->
                  Ident.same original.task_id template
                  && Path.same task.task_path (Path.Pdot (view.path, task.task_name))
              | _ -> false))
    in
    let context task =
      match application_view task with
      | Some view -> asset_context view.source.entry.scope.owner
      | None -> asset_context task.Source.task_scope
    in
    let resolve (task : Source.proof_task) =
      match task.task_application with
      | Some _ ->
          Option.first_some
            (List.find funcs ~f:(fun f ->
                 List.mem f.paths task.task_operation_path ~equal:Path.same))
            (applied_facade_operation task.task_application
               ~matches:(fun template -> function
                 | Task original -> Ident.same original.task_id template | _ -> false)
               ~operation:(function
                 | Task original -> Some original.task_operation_path | _ -> None))
      | None -> (
          match (context task).worker with
          | Some plan ->
              Option.bind (Generic_proofs.function_id plan task.task_operation_path)
                ~f:(fun id -> List.find funcs ~f:(fun f -> Ident.same f.id id))
          | None ->
              List.find funcs ~f:(fun f ->
                  List.mem f.paths task.task_operation_path ~equal:Path.same))
    in
    Task_facades.collect ~family_plan
      ~operation_types:(fun f -> function_types polymorphic_functions f types)
      ~procedure_name:proc_name
      ~given:(fun f ->
        let env = Source.annotation_env ~at:f.loc source f.environment in
        let scope = Proof_bindings.scope_for_location scoped_proofs f.loc in
        let visible = Proof_bindings.visible scoped_proofs ~scope in
        let preds =
          List.filter_map scoped_proofs.bindings ~f:(fun binding ->
              match binding.kind with
              | Predicate _ when binding.exported || visible binding ->
                  Some (binding.public_key, (binding.backend, binding.public_types))
              | _ -> None)
          @ List.filter_map scoped_proofs.applications ~f:(fun view ->
              match view.source.kind with
              | Predicate _ -> Some (view.key, (view.backend, view.types))
              | _ -> None)
          @ List.map predicates ~f:(fun (_, p, _, ts) ->
              (p.S.pred_name.pid_str, (p.pred_name.pid_str, ts)))
          @ List.map library_preds ~f:(fun (lib, p, ts) ->
              ( lib.Library_modules.source_name ^ "." ^ p.S.pred_name.pid_str,
                (lib.library_name ^ "." ^ p.pred_name.pid_str, ts) ))
        in
        let spec_funcs =
          List.filter_map source.proof ~f:(function
            | S.Proof_function declaration ->
                Some (declaration.function_name.pid_str, declaration.function_name.pid_str)
            | _ -> None)
          @ List.concat_map scoped_proofs.bindings ~f:(fun binding ->
              match binding.kind with
              | Function _ when binding.exported || visible binding ->
                  let local = binding.entry.name in
                  let local_name =
                    Option.to_list
                      (Option.bind
                         (Proof_bindings.resolve scoped_proofs ~scope ~environment:env
                            (S.Qid local)) ~f:(fun key ->
                           Option.some_if
                             (String.equal key binding.backend
                             || String.equal key binding.public_key)
                             (local.pid_str, binding.backend)))
                  in
                  (binding.backend, binding.backend)
                  :: (binding.public_key, binding.backend)
                  :: local_name
              | _ -> [])
          @ List.filter_map scoped_proofs.applications ~f:(fun view ->
              match view.source.kind with
              | Function _ -> Some (view.key, view.backend)
              | _ -> None)
        in
        let proof_support =
          {
            empty_proof_support with
            visibility_enabled = Source.visibility_required source;
            access_fields = source.proof_access_fields;
            field_encoding =
              (if Source.visibility_required source then
                 Field_encodings.resolve ~fields:frozen_fields
                   ~parameters:frozen_parameters ~inventory:scopes.inventory
                   ~disciplines:
                     (source.field_disciplines @ source.signature_field_disciplines)
               else empty_proof_support.field_encoding);
            execution_context_path = Source.mutex_context_path source.env;
            runtime_functions = task_runtime_functions;
            predicate_views =
              Path_bindings.of_list
                (List.filter_map scoped_proofs.applications ~f:(fun view ->
                     match view.source.kind with
                     | Predicate _ ->
                         Some
                           ( Path.Pdot (view.path, view.source.entry.name.pid_str),
                             view.key )
                     | _ -> None));
            resources = all_resources;
            ghost_fields = source.proof_fields;
            proof_key =
              (fun environment q ->
                Proof_bindings.resolve scoped_proofs ~scope ~environment q);
            canonical_path = Proof_bindings.canonical_owner scoped_proofs;
          }
        in
        {
          (declaration_inputs
             (function_types polymorphic_functions f types)
             ~shared:no_shared ~env ~preds ~spec_funcs ~proof_support
             ~generic_predicates:task_generic_predicates ())
          with
          procedure_signatures;
          mutex_execution = scopes.mutex_execution;
        })
      ~resolve ~context ~application_view source untyped_scoped_proofs
  in
  let task_workers =
    List.filter_map tasks ~f:(fun task ->
        Option.some_if task.Task_facades.emit task.worker)
  in
  let generic_predicate_workers = generic_predicates @ task_workers in
  let* public_predicate_instances =
    all scoped_proofs.bindings ~f:(fun binding ->
        match
          ( binding.Proof_bindings.kind,
            Generic_parameters.find generic_predicates binding.backend,
            Program_scopes.definition_resource ~source binding.entry.scope )
        with
        | Predicate _, Some worker, Some _ ->
            let* worker =
              Generic_parameters.rebind ~expand:(Datatypes.expand types)
                ~project:(Datatypes.representation_arguments types)
                ~at:binding.entry.name.pid_loc worker binding.public_types
            in
            Ok (Some { worker with key = binding.public_key })
        | _ -> Ok None)
  in
  let generic_predicates =
    generic_predicates @ List.filter_opt public_predicate_instances
  in
  let generic_predicates =
    generic_predicates
    @ List.filter_map tasks ~f:(fun task ->
        Option.some_if
          (not (List.is_empty task.Task_facades.worker.variables))
          task.worker)
  in
  let* application_predicates =
    project_predicate_applications generic_predicates scoped_proofs.applications
  in
  let generic_predicates = generic_predicates @ List.filter_opt application_predicates in
  let* imported_functions =
    all libraries ~f:(fun lib ->
        let* contracts = Procedures.library_contracts lib in
        all lib.Library_modules.signature.signature_values ~f:(fun (member, entry) ->
            let value = entry.Module_inventory.declaration in
            let path = Path.Pdot (lib.library_path, value.val_name.txt) in
            let declaration = Env.find_value path source.env in
            let* scheme =
              Polymorphic_functions.discover ~expand:(Datatypes.expand types)
                ~project:(Datatypes.representation_arguments types)
                ~at:value.val_loc declaration.val_type
            in
            let contract =
              Option.map (List.Assoc.find contracts member ~equal:String.equal) ~f:fst
            in
            (* The parameters, named by the contract's header. *)
            let rec arguments (typ : Types.type_expr) =
              match Types.get_desc typ with
              | Tarrow (_, argument, result, _) -> argument :: arguments result
              | Tpoly (typ, []) -> arguments typ
              | _ -> []
            in
            let names =
              Option.value_map
                (Option.bind contract ~f:(fun c -> c.S.header))
                ~default:[]
                ~f:(fun h ->
                  List.filter_map h.S.hd_args ~f:(function
                    | S.Lvar id -> Some (Some id)
                    | Lwild | Lunit _ -> Some None
                    | Lghost _ -> None))
            in
            let parameters =
              List.filter_mapi (arguments declaration.val_type) ~f:(fun position typ ->
                  Option.map
                    (Option.join (List.nth names position))
                    ~f:(fun id ->
                      ( position,
                        Ident.create_local id.S.pid_str,
                        id.pid_str,
                        typ,
                        id.pid_loc )))
            in
            let* callbacks =
              callbacks_of_parameters types ~name:value.val_name.txt ~contract
                ~environment:(Source.annotation_env source entry.site.environment)
                parameters
            in
            (* Callers read its given predicates and callback clauses. *)
            let qualified =
              Program_items.for_callers source lib ~environment:entry.site.environment
                ~scheme:declaration.val_type ~at:value.val_loc
            in
            let given_predicates =
              (qualified
                 {
                   S.empty_contract with
                   given = Option.value_map contract ~default:[] ~f:(fun c -> c.S.given);
                 })
                .given
            in
            let callbacks =
              List.map callbacks ~f:(fun (c : Polymorphic_functions.callback) ->
                  { c with callback_contract = qualified c.callback_contract })
            in
            (* Type variables only its contract names are its worker's last ones, which
               each call instantiates from its choices. *)
            let contract_variables =
              let named = Signature_contract.named_variables value.val_val.val_type in
              Option.value_map contract ~default:[]
                ~f:Callback_lifting.type_variable_names
              |> List.filter ~f:(fun name ->
                  not (List.Assoc.mem named name ~equal:String.equal))
              |> List.map ~f:(fun name -> (name, Btype.newgenvar ~name ()))
            in
            let scheme =
              {
                scheme with
                variables = scheme.variables @ List.map contract_variables ~f:snd;
              }
            in
            if List.is_empty scheme.variables && List.is_empty callbacks then Ok None
            else
              Ok
                (Some
                   Polymorphic_functions.
                     {
                       id = value.val_id;
                       paths = [ path ];
                       scheme;
                       restriction = None;
                       witness = None;
                       callbacks;
                       given_predicates;
                       contract_variables;
                       carried = Polymorphic_functions.fresh_carried ();
                       carries = Option.exists contract ~f:Callback_lifting.names_carried;
                       implicit_defaults =
                         Option.value_map
                           (Option.bind contract ~f:(fun c -> c.S.header))
                           ~default:[]
                           ~f:(fun h ->
                             List.filter_map h.S.hd_implicit ~f:(fun p ->
                                 Option.map p.S.implicit_default ~f:(fun d ->
                                     (p.implicit_name.pid_str, d))));
                       parameter_names =
                         List.map names ~f:(Option.map ~f:(fun (id : S.id) -> id.pid_str));
                       name =
                         lib.library_name ^ "."
                         ^ Fresh_names.fresh ("Poly$" ^ value.val_name.txt);
                       closure_interface = None;
                       loc = value.val_loc;
                     })))
  in
  let polymorphic_functions =
    polymorphic_functions @ List.filter_opt (List.concat imported_functions)
  in
  Ok
    {
      source;
      all_resources;
      all_resource_views;
      private_ra_types;
      proof_assets;
      layouts;
      frozen_fields;
      frozen_parameters;
      checked_modules;
      checked_operations;
      pure;
      polymorphic_functions;
      generic_predicates;
      generic_predicate_workers;
      runtime_destinations;
      procedure_signatures;
      atomic_operations;
      tasks;
      token_types;
      generic_models;
      resource_types;
      types;
      native_resource_members;
      generic_resource_workers;
      generic_resource_uses;
      generic_model_workers;
      imported_resource_members;
      public_resource_members;
      deferred_native_resource_members;
      pending_declarations;
      modules;
      fields;
      pending_fields;
      functions;
      lifted;
      ocaml_env;
      scoped_proofs;
      scoped_inputs;
      predicates;
      library_preds;
      procedures;
      generic_procedures;
    }
