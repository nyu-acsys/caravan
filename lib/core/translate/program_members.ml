(** The fifth phase of a program's translation: library modules, the members of checked
    views, resources, types, ghost contracts, modules, predicates, lemmas and logical
    functions, and the translated pure functions and procedures. *)

open Base
open Translate_context
open Procedures
open Program_items
open Proof_declarations
open Checked_workers

type t = {
  library_modules : (Library_modules.t * R.Member.t list) list;
  library_worker_members : (string * R.Member.t list) list;
  publication_members : (Module_inventory.checked_binding * R.Callable.t) list;
      (** The pure functions that checked operations call, published as procedures, latest
          first. *)
  generic_interfaces : R.Member.t list list;
  checked_module_members : R.Member.t list list;
  type_constructor_factories : (Module_inventory.checked_binding * R.Member.t list) list;
  action_check_lists : (structure * R.Member.t list) list;
  pending_member_lists : (structure * R.Member.t list) list;
  pred_members : (R.Callable.t * R.Callable.t list) list;
      (** The predicates, each with the predicates holding parts of it. *)
  lemma_members : R.Callable.t list;
  logical_members : R.Member.t list;
  pure_funcs : (Procedures.func * R.Member.t) list;
  procs : (Procedures.func * R.Callable.t) list;
  task_members : (string * R.Member.t list * string list) list;
  callback_interfaces : (string * R.Member.t list) list;
      (** The members of the interface of each worker's closure modules, by worker. *)
}

(* The ancestor that the interface declaration [p] promises, with its target's member
   named by [stem]. The parser admits only targets of the same interface. *)
let interface_within ~loc ~stem (p : S.predicate) =
  Option.map p.pred_ancestry ~f:(fun ancestry ->
      ( R.Name.make ~loc (stem (qualid_key ancestry.S.ancestry_target)),
        List.map ancestry.ancestry_args ~f:(fun argument ->
            R.Expr.var ~loc (R.Name.make ~loc argument.S.pid_str)) ))

let run (scopes : Program_scopes.t) (decls : Program_declarations.t)
    (proofs : Program_proofs.t) (shaped : Program_structures.t) state :
    (t * State.state, error) Result.t =
  let {
    Program_scopes.access_proofs;
    annotations;
    definition_member_name;
    definition_target;
    funcs;
    generics;
    initializations;
    inventory;
    libraries;
    linearizations;
    return_proofs;
    _;
  } =
    scopes
  in
  let mutex_execution = scopes.mutex_execution in
  let visibility_execution = Source.visibility_required scopes.source in
  let declaration_context =
    Program_scopes.declaration_context ~module_contexts:scopes.module_contexts
      ~unapplied_proofs:scopes.unapplied_proofs
  in
  let declaration_environment =
    Program_scopes.declaration_environment ~source:scopes.source
      ~unapplied_proofs:scopes.unapplied_proofs
  in
  let declaration_scope =
    Program_scopes.declaration_scope ~unapplied_proofs:scopes.unapplied_proofs
  in
  let proof_worker =
    Program_scopes.proof_worker ~module_contexts:scopes.module_contexts
      ~unapplied_proofs:scopes.unapplied_proofs
  in
  let scoped_binding =
    Program_scopes.scoped_binding ~unapplied_proofs:scopes.unapplied_proofs
  in
  let {
    Program_declarations.all_resource_views;
    all_resources;
    checked_modules;
    checked_operations;
    functions;
    layouts;
    library_preds;
    lifted;
    ocaml_env;
    predicates;
    procedure_signatures;
    pure;
    polymorphic_functions;
    generic_predicates;
    runtime_destinations;
    scoped_proofs;
    source;
    types;
    _;
  } =
    decls
  in
  let body_destination =
    Program_declarations.body_destination ~polymorphic_functions ~generics:scopes.generics
      ~module_contexts:scopes.module_contexts
      ~context_for_group:
        (Program_scopes.context_for_group ~module_contexts:scopes.module_contexts)
  in
  let body_module_context =
    Program_declarations.body_module_context ~module_contexts:scopes.module_contexts
      ~context_for_group:
        (Program_scopes.context_for_group ~module_contexts:scopes.module_contexts)
      ~generics:scopes.generics
  in
  let body_owner = Program_declarations.body_owner ~generics:scopes.generics in
  let body_proc_name =
    Program_declarations.body_proc_name ~polymorphic_functions ~generics:scopes.generics
      ~generic_procedures:decls.generic_procedures ~procedures:decls.procedures
  in
  let body_pure_name =
    Program_declarations.body_pure_name ~polymorphic_functions ~generics:scopes.generics
  in
  let body_pure_reference =
    Program_declarations.body_pure_reference ~polymorphic_functions
      ~generics:scopes.generics
  in
  let is_pure = Program_declarations.is_pure ~pure:decls.pure in
  let proc_name = Program_declarations.proc_name ~procedures:decls.procedures in
  let pure_name = Program_declarations.pure_name ~generics:scopes.generics in
  let resource_view =
    Program_declarations.resource_view ~untyped_scoped_proofs:scopes.scoped_proofs
  in
  let {
    Program_proofs.all_logical_functions;
    checked_resource_entries;
    checked_views;
    lemma_context;
    lemma_declarations;
    logical_declarations;
    preds;
    proof_support;
    spec_funcs;
    _;
  } =
    proofs
  in
  let context_owners = Program_proofs.context_owners ~source:decls.source in
  let module_context =
    Program_proofs.module_context
      ~scoped_binding:
        (Program_scopes.scoped_binding ~unapplied_proofs:scopes.unapplied_proofs)
      ~module_parameters:proofs.module_parameters
  in
  let proof_context = Program_proofs.proof_context proofs.proof_env in
  let proof_context_for =
    Program_proofs.proof_context_for proofs.proof_env
      ~declaration_context:
        (Program_scopes.declaration_context ~module_contexts:scopes.module_contexts
           ~unapplied_proofs:scopes.unapplied_proofs)
      ~declaration_scope:
        (Program_scopes.declaration_scope ~unapplied_proofs:scopes.unapplied_proofs)
      ~scoped_binding:
        (Program_scopes.scoped_binding ~unapplied_proofs:scopes.unapplied_proofs)
      ~module_parameters:proofs.module_parameters
  in
  let {
    Program_structures.ghost_args;
    past_returns;
    past_structures;
    pasts;
    shared;
    structures;
    _;
  } =
    shaped
  in
  let body_shared =
    Program_structures.body_shared
      ~body_module_context:
        (Program_declarations.body_module_context ~module_contexts:scopes.module_contexts
           ~context_for_group:
             (Program_scopes.context_for_group ~module_contexts:scopes.module_contexts)
           ~generics:scopes.generics)
      ~shared:shaped.shared ~generic_shared:shaped.generic_shared
  in
  let owner_destination =
    Program_structures.owner_destination
      ~declaration_context:
        (Program_scopes.declaration_context ~module_contexts:scopes.module_contexts
           ~unapplied_proofs:scopes.unapplied_proofs)
  in
  let shared_for_proof =
    Program_structures.shared_for_proof
      ~declaration_context:
        (Program_scopes.declaration_context ~module_contexts:scopes.module_contexts
           ~unapplied_proofs:scopes.unapplied_proofs)
      ~shared:shaped.shared ~generic_shared:shaped.generic_shared
  in
  (* Each library's module, trusted: its abstract predicates, and its values, as functions
     without arguments, and functions, as procedures with their contracts. *)
  let library_polymorphic_functions =
    List.filter polymorphic_functions ~f:(fun worker ->
        not
          (List.exists funcs ~f:(fun f -> Ident.same worker.Polymorphic_functions.id f.id)))
  in
  let library_registry =
    Path_bindings.of_list
      (List.concat_map library_polymorphic_functions ~f:(fun worker ->
           List.map worker.paths ~f:(fun path -> (path, worker))))
  in
  let* contracted_values =
    all libraries ~f:(fun (library : Library_modules.t) ->
        let* contracts = library_contracts library in
        Ok
          (List.filter_map library.signature.signature_values ~f:(fun (member, value) ->
               let path = Path.Pdot (library.library_path, member) in
               let declaration = Env.find_value path source.env in
               let callable =
                 match Datatypes.desc types declaration.val_type with
                 | Tarrow _ -> true
                 | _ -> false
               in
               Option.some_if
                 ((not callable) && List.Assoc.mem contracts member ~equal:String.equal)
                 (path, ()))))
    |> Result.map ~f:(fun values -> Path_bindings.of_list (List.concat values))
  in
  let persistent =
    List.filter_map library_preds ~f:(fun ((library : Library_modules.t), predicate, _) ->
        Option.some_if predicate.S.pred_persistent
          (library.library_name ^ "." ^ predicate.pred_name.pid_str))
  in
  (* The predicates in [lib]'s contracts by their own names: its own, then those of the
     libraries enclosing it that it does not hide. *)
  let library_own_preds (lib : Library_modules.t) =
    let rec within outer = function
      | Path.Pdot (parent, _) -> Path.same outer parent || within outer parent
      | Pident _ | Papply _ | Pextra_ty _ -> false
    in
    let declared (owner : Library_modules.t) =
      List.filter_map library_preds ~f:(fun ((lib' : Library_modules.t), p, types) ->
          Option.some_if
            (String.equal lib'.library_name owner.library_name)
            ( p.S.pred_name.pid_str,
              (owner.library_name ^ "." ^ p.pred_name.pid_str, types) ))
    in
    let rec depth = function
      | Path.Pdot (parent, _) -> 1 + depth parent
      | Pident _ | Papply _ | Pextra_ty _ -> 0
    in
    let enclosing =
      List.filter libraries ~f:(fun (outer : Library_modules.t) ->
          within outer.library_path lib.library_path)
      |> List.sort ~compare:(fun (a : Library_modules.t) (b : Library_modules.t) ->
          Int.compare (depth b.library_path) (depth a.library_path))
    in
    List.fold enclosing ~init:(declared lib) ~f:(fun preds outer ->
        preds
        @ List.filter (declared outer) ~f:(fun (name, _) ->
            not (List.Assoc.mem preds name ~equal:String.equal)))
  in
  let local_attribute (value : Typedtree.value_description) =
    Contract_attributes.local value.val_attributes
  in
  let* local_calls =
    all libraries ~f:(fun (library : Library_modules.t) ->
        all library.signature.signature_values ~f:(fun (name, value) ->
            let* local = local_attribute value.Module_inventory.declaration in
            Ok (Option.some_if local (library.library_name ^ "." ^ name))))
    |> Result.map ~f:(fun members -> List.filter_opt (List.concat members))
  in
  (* A predicate that a library declares without a definition. *)
  let abstract_library_predicate types (p : S.predicate) param_types =
    let l = loc Location.none in
    let* params =
      all (List.zip_exn p.pred_params param_types) ~f:(fun ((x, _), t) ->
          let* typ = Datatypes.typ types ~at:x.S.pid_loc t in
          Ok (t, R.Var.make ~loc:l (ident ~loc:l x.pid_str) typ))
    in
    let* implicit = implicit_parameters p in
    let explicit, implicit = List.split_n params (List.length params - implicit) in
    let kind = if p.pred_persistent then R.Callable.Inv else R.Callable.Pred in
    let within = interface_within ~loc:l ~stem:Fn.id p in
    Ok
      (R.Member.free
         (R.Member.callable
            (R.Callable.func ~loc:l ~kind ~formals:(List.map explicit ~f:snd)
               ~returns:(List.map implicit ~f:snd) ?within
               (ident ~loc:l p.pred_name.pid_str)
               None)))
  in
  let* library_emissions, state =
    State.run_from state
    @@ State.all libraries ~f:(fun (lib : Library_modules.t) ->
        let open State.Syntax in
        let* environment = State.of_result (Library_modules.environment source lib) in
        let own_preds = library_own_preds lib in
        (* In the library's contracts, its predicates go by their own names. *)
        let own_inputs =
          List.filter_map own_preds ~f:(fun (local, (qualified, _)) ->
              Option.map
                (List.Assoc.find proof_support.predicate_inputs qualified
                   ~equal:String.equal) ~f:(fun inputs -> (local, inputs)))
        in
        let ctx =
          let scope =
            Option.bind (Source.library_model source lib.library_path) ~f:(fun owner ->
                Proof_scopes.find_owner source.proof_scopes (Some owner))
          in
          let preds, spec_funcs, proof_support =
            proof_context scope preds spec_funcs proof_support
          in
          scoped_contract_context types ~shared ~environment ~proof_support ~preds
            ~primitive_namespace:[ lib.library_name ] ~generic_predicates ~spec_funcs
            ~own_preds ~own_inputs ()
        in
        let ctx =
          {
            ctx with
            given =
              {
                ctx.given with
                generic_predicates;
                polymorphic_functions = library_registry;
              };
          }
        in
        (* A predicate the library defines is translated in its own context. *)
        let* pred_members =
          State.all
            (List.filter library_preds ~f:(fun ((lib' : Library_modules.t), _, _) ->
                 String.equal lib'.library_name lib.library_name))
            ~f:(fun (_, (p : S.predicate), param_types) ->
              let worker =
                Generic_predicates.find generic_predicates
                  (lib.source_name ^ "." ^ p.pred_name.pid_str)
              in
              let types =
                Option.value_map worker ~default:types ~f:(fun worker ->
                    Generic_predicates.types worker types)
              in
              match p.pred_body with
              | Some body ->
                  let at = p.pred_name.pid_loc in
                  let declaration_name = Option.map worker ~f:Generic_predicates.member in
                  let primitive_namespace =
                    Option.value_map worker ~default:[ lib.library_name ]
                      ~f:(fun worker -> String.split worker.name ~on:'.')
                  in
                  let+ callable, _ =
                    Proof_declarations.predicate types ~shared ~ocaml_env:environment
                      ~preds:ctx.given.preds ~spec_funcs:ctx.given.spec_funcs
                      ~proof_support:ctx.given.proof_support ~generic_predicates
                      ?declaration_name ~primitive_namespace
                      ~polymorphic_functions:library_registry ~at ~structures:[] p
                      (Body body) param_types
                  in
                  (R.Member.free (R.Member.callable callable), worker)
              | None ->
                  State.of_result
                    (Result.map (abstract_library_predicate types p param_types)
                       ~f:(fun member -> (member, worker))))
        in
        let* contracts = State.of_result (library_contracts lib) in
        let+ value_members =
          State.in_procedure
          @@ State.all lib.signature.signature_values ~f:(fun (x, signature) ->
              let* signature =
                State.of_result (Library_modules.value source lib signature)
              in
              let at = signature.declaration.val_loc in
              let value = Env.find_value (Pdot (lib.library_path, x)) source.env in
              let worker =
                Path_bindings.find library_registry (Pdot (lib.library_path, x))
              in
              let ctx =
                match worker with
                | None -> ctx
                | Some worker ->
                    let types =
                      List.mapi worker.scheme.variables ~f:(fun index variable ->
                          Datatypes.variable_type ~variable
                            ~owner:(String.split worker.name ~on:'.')
                            ~parameter:("A" ^ Int.to_string index)
                            ~at:worker.loc)
                      @ (if List.is_empty worker.callbacks then []
                         else Program_declarations.callback_types worker)
                      @ types
                    in
                    {
                      ctx with
                      given =
                        {
                          ctx.given with
                          types;
                          primitive_namespace = String.split worker.name ~on:'.';
                          current_polymorphic = Some worker;
                        };
                    }
              in
              let rec arrows (t : Types.type_expr) =
                match Types.get_desc t with
                | Tarrow (_, a, r, _) ->
                    let args, result = arrows r in
                    (* A closure type keeps its name, which contracts are typed with. *)
                    let a =
                      if Datatypes.is_closure types a then a else Datatypes.expand types a
                    in
                    (a :: args, result)
                | Tpoly (t, []) -> arrows t
                | _ -> ([], t)
              in
              let args, result = arrows value.val_type in
              let contract =
                Option.map (List.Assoc.find contracts x ~equal:String.equal) ~f:fst
              in
              let* () =
                State.of_result
                  (Option.value_map contract ~default:(Ok ()) ~f:(fun contract ->
                       Signature_contract.lowerable
                         ~value_paths:(Library_modules.value_paths lib)
                         source signature ~environment contract))
              in
              (* Its contract's types as the program names them. *)
              let contract =
                Option.map contract
                  ~f:
                    (Program_items.for_callers ~names:false source lib
                       ~environment:signature.site.environment ~scheme:value.val_type
                       ~at:signature.declaration.val_loc)
              in
              (* A function with callbacks runs them in the caller's thread, which it
                 takes where the program tracks it. *)
              let with_callbacks =
                Option.exists worker ~f:(fun worker ->
                    not (List.is_empty worker.callbacks))
              in
              let ctx =
                if not with_callbacks then ctx
                else
                  {
                    ctx with
                    given = { ctx.given with mutex_execution; visibility_execution };
                  }
              in
              (* A function with callbacks has its given predicates and the interface of
                 its closures. *)
              (* Its worker's given predicates have the library's types qualified. *)
              let given_contract =
                match (worker, contract) with
                | Some worker, Some contract ->
                    Some { contract with S.given = worker.given_predicates }
                | _ -> contract
              in
              let* given =
                State.of_result
                  (with_contract_given_predicates ctx.given given_contract ~environment)
              in
              let ctx = { ctx with given } in
              let* interface =
                match worker with
                | Some worker when not (List.is_empty worker.callbacks) ->
                    callback_interface ~given ~contract worker
                | _ -> State.return []
              in
              (* One that may raise raises what its contract declares. *)
              let raising =
                Option.bind contract ~f:(fun contract ->
                    Option.some_if (raising_contract contract)
                      (Exceptions.declared_raises
                         ~resolve:(Exceptions.resolver ctx.given.types ctx.given.env)
                         contract))
              in
              let* local = State.of_result (local_attribute signature.declaration) in
              let+ members =
                match (args, contract) with
                | [], _ ->
                    library_value_members ctx ~at ~name:x ~result ~persistent contract
                | _ when local ->
                    library_local_members ctx ~at ~name:x ~args ~result ~persistent
                      contract
                | _, Some contract when contract.pure ->
                    library_pure_members ctx ~at ~name:x ~args ~result contract
                | _ ->
                    let execution =
                      Option.exists
                        (List.Assoc.find procedure_signatures
                           (lib.library_name ^ "." ^ x)
                           ~equal:String.equal)
                        ~f:(fun signature -> signature.procedure_execution)
                    in
                    let ctx =
                      if with_callbacks then ctx
                      else
                        {
                          ctx with
                          given =
                            {
                              ctx.given with
                              mutex_execution = execution;
                              visibility_execution = execution && visibility_execution;
                            };
                        }
                    in
                    let* opens =
                      State.of_result
                        (Contract_attributes.empty_opens
                           signature.declaration.val_attributes)
                    in
                    let opens = Option.map opens ~f:(fun at -> (loc at, [])) in
                    let callback_masks =
                      Option.value_map worker ~default:[] ~f:(fun worker ->
                          List.map worker.callbacks ~f:(fun callback ->
                              ( Polymorphic_functions.callback_mask worker callback,
                                callback.callback_position )))
                    in
                    State.map
                      (library_function ?raising ?opens ~callback_masks ctx ~at ~name:x
                         ~args ~result contract)
                      ~f:List.return
              in
              let members =
                List.map members ~f:(fun member ->
                    R.Member.free (R.Member.callable member))
              in
              begin match worker with
              | None -> (members, [], interface)
              | Some worker -> ([], [ (worker.name, members) ], interface)
              end)
        in
        let ordinary_predicates =
          List.filter_map pred_members ~f:(function
            | member, None -> Some member
            | _, Some _ -> None)
        in
        let predicate_workers =
          List.filter_map pred_members ~f:(function
            | member, Some worker -> Some (worker.name, [ member ])
            | _, None -> None)
        in
        ( lib,
          ordinary_predicates @ List.concat_map value_members ~f:(fun (m, _, _) -> m),
          predicate_workers @ List.concat_map value_members ~f:(fun (_, w, _) -> w),
          List.concat_map value_members ~f:(fun (_, _, i) -> i) ))
  in
  let library_modules =
    List.map library_emissions ~f:(fun (library, members, _, _) -> (library, members))
  in
  let library_worker_members =
    List.concat_map library_emissions ~f:(fun (_, _, workers, _) -> workers)
  in
  let library_callback_interfaces =
    List.concat_map library_emissions ~f:(fun (_, _, _, interfaces) -> interfaces)
  in
  let checked_predicates predicates =
    List.filter predicates ~f:(fun (key, _) ->
        List.exists checked_resource_entries ~f:(fun (_, checked, _, _) ->
            String.equal key checked))
  in
  (* The exceptions an operation may raise, as its contract declares them. *)
  let declared_raising ctx contract =
    Option.bind contract ~f:(fun contract ->
        Option.some_if (raising_contract contract)
          (Exceptions.declared_raises
             ~resolve:(Exceptions.resolver ctx.given.types ctx.given.env)
             contract))
  in
  (* The context of the requested [operation] of [view], with its arguments' and result's
     types. *)
  let view_operation_context ?(abstract = false) ?(primitive_namespace = [])
      (view : checked_view) operation =
    let signature = operation.operation_signature in
    let* () =
      check_adapter_shape ~at:signature.site.item_loc operation.operation_contract
    in
    let* raw_resources =
      all view.view_resources ~f:(fun (formal, resource) ->
          let environment =
            Source.annotation_env source formal.Module_inventory.site.environment
          in
          let* ts =
            Proof_bindings.parameter_types environment formal.declaration.pred_params
          in
          let ts =
            Compiler_types.map_group ts ~f:(fun typ ->
                Subst.type_expr signature.origin_projection
                  (Subst.type_expr formal.substitution typ))
          in
          Ok (formal.declaration, resource.resource_backend, ts))
    in
    let own_preds =
      List.map raw_resources ~f:(fun (p, target, ts) ->
          (p.S.pred_name.pid_str, (target, ts)))
    in
    let* own_inputs =
      all raw_resources ~f:(fun (p, _, ts) ->
          let* count = implicit_parameter_count ~kind:"predicate" p.S.pred_params in
          Ok
            (Option.map count ~f:(fun count ->
                 (p.pred_name.pid_str, List.length ts - count))))
    in
    let* environment =
      Proof_types.realize_signature_ghost_environment source
        ~substitution:view.view_binding.parameter_substitution
        (List.map view.view_binding.expected.signature_ghost_modules
           ~f:(fun (_, formal) -> formal.Module_inventory.ghost_declaration))
        (Source.annotation_env source signature.site.environment)
    in
    let types =
      List.map view.view_types ~f:(fun data ->
          Datatypes.with_paths data
            (List.map
               (data.Datatypes.paths
               @ Option.to_list (Option.map data.id ~f:(fun id -> Path.Pident id)))
               ~f:(Subst.type_path signature.origin_projection)))
    in
    let ctx =
      scoped_contract_context types ~shared ~environment
        ~proof_support:{ proof_support with strict_source_types = true }
        ~preds ~spec_funcs ~own_preds ~own_inputs:(List.filter_opt own_inputs)
        ~primitive_namespace ~generic_predicates ()
    in
    let* ctx = enrich_predicates ctx own_preds in
    let ctx =
      { ctx with given = { ctx.given with mutex_execution; visibility_execution } }
    in
    let ctx = operation_context ~abstract ~primitive_namespace operation ctx in
    let ctx =
      if Option.exists operation.operation_contract ~f:(fun c -> c.S.pure) then
        pure_contract_context ctx
      else ctx
    in
    let predicates q =
      let env =
        {
          ctx;
          data = ctx.given.types;
          funcs = ctx.given.spec_funcs;
          vars = [];
          var_types = [];
          logical_definition = false;
        }
      in
      Option.map
        (List.Assoc.find ctx.given.preds (logical_key env q) ~equal:String.equal)
        ~f:snd
    in
    let* () =
      match operation.operation_contract with
      | None -> Ok ()
      | Some contract ->
          let* () = Signature_contract.lowerable source signature ~environment contract in
          (* Closure values in a contract are of the program's closure variants. *)
          Signature_contract.check
            ~logical_types:(source.logical_types @ ctx.given.types)
            ~restricted:true ~predicates ~environment source signature contract
    in
    let args, result =
      Signature_contract.arguments signature.declaration.val_val.val_type
    in
    let* () =
      if List.is_empty args then
        unsupported signature.site.item_loc
          "A non-function value in a checked module signature"
      else Ok ()
    in
    Ok (ctx, args, result)
  in
  (* The contract of [operation] as [view] requests it, with its context and that
     context's own state. *)
  let pure_operation operation =
    Option.exists operation.operation_contract ~f:(fun c -> c.S.pure)
  in
  let operation_pure_target ctx operation =
    String.concat ~sep:"."
      (ctx.given.primitive_namespace
      @ [
          library_pure_name
            (if List.is_empty ctx.given.primitive_namespace then operation.operation_name
             else operation.operation_member);
        ])
  in
  let prepare_view_operation ?(abstract = false) ?(primitive_namespace = []) view
      operation =
    let open State.Syntax in
    let* ctx, args, result =
      State.of_result
        (view_operation_context ~abstract ~primitive_namespace view operation)
    in
    let* () =
      match operation.operation_contract with
      | Some contract when contract.S.pure ->
          validate_pure_contract ctx ~at:operation.operation_signature.site.item_loc ~args
            contract
      | _ -> State.return ()
    in
    let* expected, local =
      State.within State.new_local
        (prepare_callable ~validate:true
           ?raising:(declared_raising ctx operation.operation_contract)
           ctx ~at:operation.operation_signature.site.item_loc ~args ~result
           operation.operation_contract)
    in
    let* () =
      if pure_operation operation && not (List.is_empty expected.prepared_implicit) then
        State.of_result
          (unsupported operation.operation_signature.site.item_loc
             "A pure checked module operation with implicit parameters")
      else State.return ()
    in
    let expected =
      if pure_operation operation then
        {
          expected with
          prepared_ensures =
            expected.prepared_ensures
            @ pure_result_equality ~at:operation.operation_signature.site.item_loc
                ~target:(operation_pure_target ctx operation)
                expected;
        }
      else expected
    in
    State.return (ctx, local, args, result, expected)
  in
  let operation_logical_member ctx operation prepared ?body ?(inherit_contract = false) ()
      =
    let open State.Syntax in
    if not (pure_operation operation) then State.return []
    else
      let at = operation.operation_signature.site.item_loc in
      let _, result =
        Signature_contract.arguments
          operation.operation_signature.declaration.val_val.val_type
      in
      let* typ = State.typ ctx ~at result in
      let logical =
        pure_logical_member ~at
          ~name:(library_pure_name operation.operation_member)
          ?body ~inherit_contract prepared typ
      in
      State.return [ R.Member.callable logical ]
  in
  let resource_stem view name =
    match Generic_modules.application_for_binding generics view.view_binding with
    | None -> name
    | Some (group, _) -> List.Assoc.find_exn group.resources name ~equal:String.equal
  in
  let owned_view view owner =
    {
      view with
      view_resources =
        List.map view.view_resources ~f:(fun (formal, resource) ->
            let stem =
              resource_stem view formal.Module_inventory.declaration.pred_name.pid_str
            in
            (formal, { resource with resource_backend = owner ^ "." ^ stem }));
    }
  in
  let symbolic_view group owner =
    let view =
      List.find_exn checked_views ~f:(fun view ->
          Module_inventory.same_binding view.view_binding
            group.Generic_modules.representative.argument)
    in
    {
      view with
      view_types =
        Generic_modules.types group ~owner
        @ (let root =
             List.find_exn generics ~f:(fun root ->
                 String.equal root.Generic_modules.name group.name)
           in
           Option.value_map root.world ~default:[] ~f:(fun world ->
               List.concat_map (Generic_modules.parameter_groups root) ~f:(fun stage ->
                   Generic_modules.world_types stage ~owner:[ world ])))
        @ types;
      view_resources =
        List.map view.view_resources ~f:(fun (formal, resource) ->
            let stem =
              List.Assoc.find_exn group.resources
                formal.Module_inventory.declaration.pred_name.pid_str ~equal:String.equal
            in
            ( formal,
              {
                resource with
                resource_backend = String.concat ~sep:"." (owner @ [ stem ]);
              } ));
    }
  in
  (* The forwarding procedures of the checked operations, the pure functions they call
     published as procedures, and the contracts the operations' paths were prepared with. *)
  let* (adapter_members, publication_members), state =
    State.run_from state
    @@ State.map ~f:(fun (adapters, _, _, publication_members) ->
        (List.rev adapters, publication_members))
    @@ State.fold
         (List.filter checked_operations ~f:(fun operation ->
              not (Module_inventory.formal_binding inventory operation.operation_binding)))
         ~init:([], [], [], [])
         ~f:(fun
             (adapters, checked_prepared, publications, publication_members) operation ->
           let open State.Syntax in
           let binding = operation.operation_binding in
           let view =
             List.find_exn checked_views ~f:(fun view ->
                 phys_equal view.view_binding binding)
           in
           let signature = operation.operation_signature in
           let at = binding.site.item_loc in
           let member = signature.declaration.val_name.txt in
           let actual_path = Path.Pdot (binding.actual_path, member) in
           let checked =
             List.find_exn checked_modules ~f:(fun checked ->
                 phys_equal checked.Checked_modules.binding binding)
           in
           let* ctx, local, args, result, expected =
             prepare_view_operation (owned_view view checked.name) operation
           in
           let* ( (actual, actual_contract, actual_projection, actual_at, actual_name),
                  publications,
                  publication_members ) =
             match
               List.Assoc.find checked_prepared
                 (actual_path, pure_operation operation)
                 ~equal:(fun (left, pure) (right, other) ->
                   Path.same left right && Bool.equal pure other)
             with
             | Some info ->
                 let* () =
                   if Option.is_some operation.operation_worker then
                     State.of_result
                       (unsupported at
                          "A polymorphic operation forwarded through a previously \
                           checked module view")
                   else State.return ()
                 in
                 State.return (info, publications, publication_members)
             | None
               when Module_inventory.symbolic_binding inventory binding
                    && not
                         (List.is_empty
                            (Module_context.for_location scopes.module_contexts
                               binding.site.item_loc)
                              .parameters) ->
                 let formal =
                   List.find checked_operations ~f:(fun formal ->
                       Module_inventory.formal_binding inventory formal.operation_binding
                       && List.mem formal.operation_paths actual_path ~equal:Path.same)
                 in
                 let context =
                   Module_context.for_location scopes.module_contexts
                     binding.site.item_loc
                 in
                 let symbolic =
                   Option.bind formal ~f:(fun formal ->
                       Option.map
                         (List.find context.parameters ~f:(fun parameter ->
                              Module_inventory.same_binding formal.operation_binding
                                parameter.Generic_proofs.instance.argument))
                         ~f:(fun parameter -> (formal, parameter.generic)))
                 in
                 begin match symbolic with
                 | None ->
                     State.of_result
                       (unsupported at
                          "A symbolic module argument without an enclosing parameter \
                           operation")
                 | Some (formal, stage) ->
                     let owner = context.namespace @ [ stage.parameter ] in
                     let formal_view = symbolic_view stage owner in
                     let* _, _, _, _, actual =
                       prepare_view_operation ~abstract:true ~primitive_namespace:owner
                         formal_view formal
                     in
                     let projection =
                       checked_type_substitution formal.operation_binding
                         formal.operation_binding.actual_path
                     in
                     let target =
                       String.concat ~sep:"." (owner @ [ formal.operation_member ])
                     in
                     State.return
                       ( ( actual,
                           formal.operation_contract,
                           projection,
                           formal.operation_signature.site.item_loc,
                           target ),
                         publications,
                         publication_members )
                 end
             | None -> (
                 match
                   List.find funcs ~f:(fun f ->
                       List.mem f.paths actual_path ~equal:Path.same)
                 with
                 | Some f ->
                     let context = body_module_context f in
                     let projection =
                       Program_declarations.source_function_projection ~generics context f
                     in
                     let preds, spec_funcs, proof_support =
                       module_context
                         ~namespace:(Qualified_name.of_string (proc_name f)).path context
                         ~projection
                         (proof_context ~current_procedure:(proc_name f) ~at:f.loc
                            (Some context.scope) preds spec_funcs proof_support)
                     in
                     let* () =
                       State.of_result (check_adapter_shape ~at:f.loc f.contract)
                     in
                     let* () =
                       if (not (List.is_empty f.captured)) || Option.is_some f.role then
                         State.of_result
                           (unsupported at
                              "A pure or lifted operation in a checked module binding")
                       else State.return ()
                     in
                     let actual_ctx =
                       spec_context types ~shared ~ocaml_env:f.environment ~proof_support
                         ~preds ~spec_funcs ~generic_predicates ()
                     in
                     let actual_ctx =
                       {
                         actual_ctx with
                         given =
                           { actual_ctx.given with mutex_execution; visibility_execution };
                       }
                     in
                     let actual_ctx =
                       if pure_operation operation then pure_contract_context actual_ctx
                       else actual_ctx
                     in
                     let* () =
                       if pure_operation operation && not (is_pure f) then
                         State.of_result
                           (error at
                              "A pure module operation requires a pure implementation")
                       else State.return ()
                     in
                     let worker =
                       Program_declarations.applied_function_worker ~generics
                         ~polymorphic_functions ~groups:[]
                         ~canonical:(canonical_member shared) f
                     in
                     let* actual_ctx, actual_target, project =
                       actual_operation_context ctx view operation ~native:f
                         ~declaration:f.scheme_type ~worker
                         ~target:
                           (if pure_operation operation then body_pure_name f
                            else proc_name f)
                         actual_ctx
                     in
                     let actual_args =
                       List.filter_map f.params ~f:(fun p ->
                           match p.Typedtree.fp_kind with
                           | Tparam_pat pat -> Some pat.pat_type
                           | _ -> None)
                     in
                     let* () =
                       match f.contract with
                       | Some contract when pure_operation operation ->
                           validate_pure_contract actual_ctx ~at:f.loc ~args:actual_args
                             contract
                       | Some _ | None -> State.return ()
                     in
                     State.in_procedure
                     @@
                     let* prepared =
                       prepare_callable
                         ?raising:(declared_raising actual_ctx f.contract)
                         actual_ctx ~at:f.loc ~args:actual_args ~result:f.body.exp_type
                         f.contract
                     in
                     let prepared =
                       {
                         prepared with
                         prepared_implicit =
                           List.map prepared.prepared_implicit
                             ~f:(fun (name, raven, typ, backend, loc) ->
                               (name, raven, project typ, backend, loc));
                       }
                     in
                     let prepared =
                       if pure_operation operation then
                         {
                           prepared with
                           prepared_ensures =
                             prepared.prepared_ensures
                             @ pure_result_equality ~at:f.loc ~target:actual_target
                                 prepared;
                         }
                       else prepared
                     in
                     let* () =
                       if
                         (not
                            (List.is_empty
                               (Option.value
                                  (List.Assoc.find pasts (proc_name f) ~equal:String.equal)
                                  ~default:[])))
                         || not
                              (List.is_empty
                                 (Option.value
                                    (List.Assoc.find past_returns (proc_name f)
                                       ~equal:String.equal)
                                    ~default:[]))
                       then
                         State.of_result
                           (unsupported at
                              "A history contract in a checked module binding")
                       else State.return ()
                     in
                     let+ target, publications, publication_members =
                       if (not (is_pure f)) || Option.is_some operation.operation_worker
                       then State.return (actual_target, publications, publication_members)
                       else
                         match
                           List.Assoc.find publications actual_target ~equal:String.equal
                         with
                         | Some publication ->
                             State.return (publication, publications, publication_members)
                         | None ->
                             let publication =
                               Fresh_names.fresh ("published_" ^ f.raven_name)
                             in
                             let+ body =
                               forwarding_body ~at ~self:publication ~target:actual_target
                                 ~result:f.body.exp_type ~atomic:false prepared
                             in
                             ( publication,
                               (actual_target, publication) :: publications,
                               ( binding,
                                 prepared_member ~at ~name:publication (Some body)
                                   prepared )
                               :: publication_members )
                     in
                     let projection =
                       match Generic_modules.member generics f.id with
                       | Some (_, application, _) ->
                           Generic_proofs.implementation_projection application.source
                             application.source.identity
                       | None -> Subst.identity
                     in
                     let projection =
                       List.fold all_resource_views ~init:projection
                         ~f:(fun projection resource ->
                           let path =
                             Path.Pdot (binding.actual_path, resource.Source.resource_name)
                           in
                           if
                             Path.same
                               (Proof_bindings.canonical_owner scoped_proofs
                                  resource.resource_path)
                               (Proof_bindings.canonical_owner scoped_proofs path)
                           then Subst.add_module resource.resource_id path projection
                           else projection)
                     in
                     let projection =
                       List.fold types ~init:projection ~f:(fun projection data ->
                           match data.Datatypes.id with
                           | None -> projection
                           | Some id -> (
                               match
                                 List.find data.paths ~f:(function
                                   | Path.Pdot (parent, _) ->
                                       Path.same parent binding.actual_path
                                   | _ -> false)
                               with
                               | None -> projection
                               | Some path -> Subst.add_type id path projection))
                     in
                     ( (prepared, f.contract, projection, f.loc, target),
                       publications,
                       publication_members )
                 | None ->
                     let library =
                       List.find libraries ~f:(fun lib ->
                           Path.same lib.Library_modules.library_path binding.actual_path)
                     in
                     begin match library with
                     | None ->
                         State.of_result
                           (unsupported at
                              "A checked module argument without a supported operation \
                               contract")
                     | Some lib ->
                         let* contracts = State.of_result (library_contracts lib) in
                         let contract =
                           Option.map
                             (List.Assoc.find contracts member ~equal:String.equal)
                             ~f:fst
                         in
                         let* () = State.of_result (check_adapter_shape ~at contract) in
                         let value =
                           Env.find_value actual_path binding.site.environment
                         in
                         let actual_args, actual_result =
                           Signature_contract.arguments value.val_type
                         in
                         let own_preds = library_own_preds lib in
                         let own_inputs =
                           List.filter_map own_preds ~f:(fun (local, (target, _)) ->
                               Option.map
                                 (List.Assoc.find proof_support.predicate_inputs target
                                    ~equal:String.equal) ~f:(fun count -> (local, count)))
                         in
                         let* environment =
                           State.of_result (Library_modules.environment source lib)
                         in
                         let* () =
                           State.of_result
                             (match
                                ( contract,
                                  List.Assoc.find lib.signature.signature_values member
                                    ~equal:String.equal )
                              with
                             | Some contract, Some signature ->
                                 Result.bind (Library_modules.value source lib signature)
                                   ~f:(fun signature ->
                                     Signature_contract.lowerable source signature
                                       ~environment contract)
                             | None, _ -> Ok ()
                             | Some _, None ->
                                 unsupported at
                                   "An imported module operation without a source \
                                    declaration")
                         in
                         let actual_ctx =
                           scoped_contract_context types ~shared ~environment
                             ~primitive_namespace:[ lib.library_name ] ~generic_predicates
                             ~proof_support ~preds ~spec_funcs ~own_preds ~own_inputs ()
                         in
                         let* actual_ctx, actual_target, project =
                           actual_operation_context ctx view operation
                             ~declaration:value.val_type
                             ~worker:(Path_bindings.find library_registry actual_path)
                             ~target:(lib.library_name ^ "." ^ member)
                             actual_ctx
                         in
                         let+ prepared =
                           State.in_procedure
                             (prepare_callable
                                ?raising:(declared_raising actual_ctx contract)
                                actual_ctx ~at:value.val_loc ~args:actual_args
                                ~result:actual_result contract)
                         in
                         let prepared =
                           {
                             prepared with
                             prepared_implicit =
                               List.map prepared.prepared_implicit
                                 ~f:(fun (name, raven, typ, backend, loc) ->
                                   (name, raven, project typ, backend, loc));
                           }
                         in
                         ( ( prepared,
                             contract,
                             Subst.identity,
                             value.val_loc,
                             actual_target ),
                           publications,
                           publication_members )
                     end)
           in
           let* () =
             if
               pure_operation operation
               && (not
                     (List.exists funcs ~f:(fun f ->
                          List.mem f.paths actual_path ~equal:Path.same)))
               && not (Option.exists actual_contract ~f:(fun c -> c.S.pure))
             then
               State.of_result
                 (error at
                    ~related:[ (actual_at, "The actual operation's contract") ]
                    "A pure module operation requires a pure implementation contract")
             else State.return ()
           in
           let* () =
             State.of_result
             @@
             if
               Bool.equal
                 (logical_contract actual_contract)
                 (logical_contract operation.operation_contract)
             then Ok ()
             else
               error at
                 "The module operation has a different ordinary or logically atomic \
                  contract kind"
           in
           let* () =
             State.of_result
               (Callable_contract.check ~at
                  ~related:[ (actual_at, "The actual operation's contract") ]
                  ~expected:operation.operation_contract ~actual:actual_contract ())
           in
           let signature_implicit prepared =
             List.filter (List.zip_exn prepared.prepared_implicit prepared.prepared_roles)
               ~f:(fun ((source, _, _, _, _), _) ->
                 not
                   (List.Assoc.mem prepared.prepared_execution_aliases source
                      ~equal:String.equal))
             |> List.unzip
           in
           let expected_implicit, expected_roles = signature_implicit expected
           and actual_implicit, actual_roles = signature_implicit actual in
           let* () =
             State.of_result
             @@
             if
               List.length expected_implicit = List.length actual_implicit
               && Poly.equal expected_roles actual_roles
             then Ok ()
             else
               unsupported at
                 "Different implicit argument shapes in a checked module binding"
           in
           let* () =
             State.of_result
             @@
             if
               List.for_all2_exn expected_implicit actual_implicit
                 ~f:(fun (_, _, a, _, _) (_, _, b, _, _) ->
                   let expected_type =
                     Proof_bindings.public_type scoped_proofs
                       (Subst.type_expr view.view_actual_substitution
                          (Subst.type_expr signature.substitution a))
                   in
                   let actual_type =
                     Proof_bindings.public_type scoped_proofs
                       (Subst.type_expr binding.parameter_substitution
                          (Subst.type_expr actual_projection b))
                   in
                   Ctype.is_equal
                     (Source.annotation_env source binding.site.environment)
                     false [ expected_type ] [ actual_type ])
             then Ok ()
             else error at "The module operation has different implicit argument types"
           in
           let* () =
             State.of_result
             @@
             if
               List.exists
                 (args @ [ result ]
                 @ List.map expected_implicit ~f:(fun (_, _, t, _, _) -> t))
                 ~f:(contains_atomic_token view.view_types)
             then unsupported at "Public atomic-update tokens in a checked module binding"
             else Ok ()
           in
           let* () =
             State.of_result
             @@
             if
               Option.is_some actual.prepared_outcome
               && Option.is_none expected.prepared_outcome
             then
               error at
                 ~related:[ (actual_at, "The actual operation's contract") ]
                 "The module operation may raise an exception this view does not declare"
             else Ok ()
           in
           (* An operation that may raise forwards its outcome with its result; one that
              never raises, behind a view that may, raises none. *)
           let l = loc at in
           let var x = R.Expr.var ~loc:l (name ~loc:l x) in
           let result_targets =
             if expected.prepared_returns_value then [ var "r" ] else []
           in
           let targets, no_outcome =
             match (expected.prepared_outcome, actual.prepared_outcome) with
             | Some (raised, _), Some _ -> (result_targets @ [ var raised ], [])
             | Some (raised, typ), None ->
                 ( result_targets,
                   [
                     R.Stmt.assign ~loc:l
                       [ var raised ]
                       (R.Stmt.expr_rhs (no_exception ~loc:l typ));
                   ] )
             | None, _ -> (result_targets, [])
           in
           let* body, _ =
             State.within local
               (forwarding_body ~actual ~targets ~at
                  ~self:
                    (Option.value ctx.given.current_procedure
                       ~default:operation.operation_name)
                  ~target:actual_name ~result
                  ~atomic:(logical_contract operation.operation_contract)
                  expected)
           in
           let body = body @ no_outcome in
           let related =
             [
               (signature.site.item_loc, "The requested module operation");
               (actual_at, "The actual module operation");
             ]
           in
           let* () =
             State.iter
               [
                 ( R.Diagnostic.Precondition,
                   "The module argument's precondition is not provided by this view" );
                 ( Postcondition,
                   "The module argument does not establish this view's postcondition" );
                 ( Commit,
                   "The module argument does not establish this view's atomic \
                    postcondition" );
                 ( Abortable_call,
                   "This view's atomic update may not be restorable if the actual \
                    operation aborts" );
               ]
               ~f:(fun (code, message) ->
                 State.record_origin { at; code; message; related })
           in
           let* () =
             State.record_origin
               {
                 at = { at with loc_start = at.loc_end };
                 code = Postcondition;
                 message =
                   "The module argument does not establish this view's postcondition";
                 related;
               }
           in
           let checked_prepared =
             List.fold operation.operation_paths ~init:checked_prepared
               ~f:(fun checked_prepared path ->
                 let projection =
                   match path with
                   | Path.Pdot (parent, _) -> checked_type_substitution binding parent
                   | _ -> view.view_source_substitution
                 in
                 ( (path, pure_operation operation),
                   ( expected,
                     operation.operation_contract,
                     projection,
                     signature.site.item_loc,
                     operation.operation_name ) )
                 :: checked_prepared)
           in
           (* Grouped adapters inherit their instantiated interface contracts. *)
           let inherit_contract =
             List.exists checked_modules ~f:(fun checked ->
                 phys_equal checked.Checked_modules.binding binding
                 && Option.is_none checked.target)
           in
           let* logical =
             if not (pure_operation operation) then State.return []
             else
               let target =
                 match
                   List.find funcs ~f:(fun f ->
                       List.mem f.paths actual_path ~equal:Path.same)
                 with
                 | Some f -> body_pure_name f
                 | None
                   when List.exists checked_operations ~f:(fun formal ->
                            Module_inventory.formal_binding inventory
                              formal.operation_binding
                            && List.mem formal.operation_paths actual_path
                                 ~equal:Path.same) ->
                     library_pure_name actual_name
                 | None ->
                     Option.value_map
                       (Path_bindings.find proof_support.runtime_functions actual_path)
                       ~default:(library_pure_name actual_name)
                       ~f:Qualified_name.to_string
               in
               let body =
                 R.Expr.call ~loc:(loc at)
                   (qualified_name ~loc:(loc at) target)
                   expected.prepared_args
               in
               operation_logical_member ctx operation expected ~body ~inherit_contract ()
           in
           let member =
             if inherit_contract then
               R.Callable.proc ~loc:(loc at) ~atomic:expected.prepared_physical_atomic
                 ~formals:expected.prepared_formals ~returns:expected.prepared_returns
                 (ident ~loc:(loc at) operation.operation_member)
                 (Some body)
             else
               prepared_member ~at ~name:operation.operation_member (Some body) expected
           in
           State.return
             ( (operation, ctx, expected, member, logical) :: adapters,
               checked_prepared,
               publications,
               publication_members ))
  in
  let resource_members ~owner ~stem view ~aliases =
    let member_stem = stem in
    let open State.Syntax in
    let+ members =
      State.all view.view_resources ~f:(fun (formal, resource) ->
          let p = formal.Module_inventory.declaration in
          let at = p.pred_name.pid_loc in
          let l = loc at in
          let environment = Source.annotation_env source formal.site.environment in
          let* parameter_types =
            State.of_result (Proof_bindings.parameter_types environment p.pred_params)
          in
          let parameter_types =
            Compiler_types.map_group parameter_types
              ~f:(Subst.type_expr formal.substitution)
          in
          let* implicit = State.of_result (implicit_parameters p) in
          let stem = stem p.pred_name.pid_str in
          let target = owner ^ "." ^ stem in
          let* worker =
            State.of_result
              (Generic_predicates.discover
                 ~expand:(Datatypes.expand view.view_types)
                 ~project:(Datatypes.representation_arguments view.view_types)
                 ~key:target ~name:(resource_worker_name target) ~at
                 ~explicit:(List.length parameter_types - implicit)
                 parameter_types)
          in
          let worker = { worker with member = stem } in
          let generic = not (List.is_empty worker.variables) in
          let contract_stem = "Poly$" ^ stem ^ "$Contract" in
          let namespace =
            if not generic then String.split owner ~on:'.'
            else if aliases then String.split worker.name ~on:'.'
            else String.split (owner ^ "." ^ contract_stem) ~on:'.'
          in
          let types =
            if not generic then view.view_types
            else
              Generic_predicates.types
                { worker with name = String.concat ~sep:"." namespace }
                view.view_types
          in
          let ctx =
            scoped_contract_context types ~shared ~environment ~proof_support ~preds
              ~spec_funcs ~own_preds:[] ~own_inputs:[] ~generic_predicates
              ~primitive_namespace:namespace ()
          in
          let* vars =
            State.all (List.zip_exn p.pred_params parameter_types) ~f:(fun ((id, _), t) ->
                let+ typ = State.typ ctx ~at:id.S.pid_loc t in
                R.Var.make ~loc:l (ident ~loc:l id.pid_str) typ)
          in
          let formals, returns = List.split_n vars (List.length vars - implicit) in
          let within = interface_within ~loc:l ~stem:member_stem p in
          let* target =
            if not aliases then State.return resource.resource_backend
            else
              match
                Generic_predicates.find ~target:resource.resource_backend
                  generic_predicates resource.resource_backend
              with
              | None -> State.return resource.resource_backend
              | Some actual ->
                  let* arguments =
                    State.of_result
                      (Generic_predicates.instantiate ~environment
                         ~opaque:(Datatypes.is_opaque types)
                         ~expand:(Datatypes.expand types)
                         ~project:(Datatypes.representation_arguments types)
                         ~at actual
                         (List.map parameter_types ~f:Option.some))
                  in
                  let+ instance =
                    State.value_instance ctx ~at ~target:actual.name ~arguments
                  in
                  instance ^ "." ^ Generic_predicates.member actual
          in
          let member =
            if aliases then
              let kind =
                if p.pred_persistent then R.Callable.Invariant else R.Callable.Predicate
              in
              R.Callable.resource_alias ~loc:l ~kind ~formals ~returns (ident ~loc:l stem)
                (qualified_name ~loc:l target)
            else
              let kind = if p.pred_persistent then R.Callable.Inv else R.Callable.Pred in
              R.Callable.func ~loc:l ~kind ~formals ~returns ?within (ident ~loc:l stem)
                None
          in
          if not generic then State.return [ R.Member.callable member ]
          else
            let params =
              List.mapi worker.variables ~f:(fun index _ ->
                  ( ident ~loc:l ("A" ^ Int.to_string index),
                    qualified_name ~loc:l Prelude.value_interface ))
            in
            let+ support = worker_support ~namespace ~at () in
            if aliases then
              [
                R.Member.module_ ~loc:l ~params
                  ~implements:[ (qualified_name ~loc:l contract_stem, []) ]
                  (ident ~loc:l ("Poly$" ^ stem))
                  (support @ [ R.Member.callable member ]);
              ]
            else
              [
                R.Member.module_ ~loc:l ~interface:true ~params
                  (ident ~loc:l contract_stem)
                  (support @ [ R.Member.callable member ]);
                R.Member.instance ~loc:l
                  (ident ~loc:l ("Poly$" ^ stem))
                  (qualified_name ~loc:l contract_stem);
              ])
    in
    List.concat members
  in
  let make_type_constructor_factory ~owner ~types ~name declaration =
    let open State.Syntax in
    let at = declaration.Typedtree.typ_loc in
    let namespace = owner @ [ name ] in
    let given_types, applied =
      Generic_type_families.context ~owner:namespace ~types declaration
    in
    let ctx =
      spec_context given_types ~shared ~ocaml_env:source.env ~proof_support ~preds
        ~spec_funcs ()
    in
    let* _ = State.dictionaries_given ctx.given ~at [ applied ] in
    let* support = worker_support ~namespace ~at () in
    State.of_result
      (Generic_type_families.implementation ~loc:(loc at) ~owner ~types ~name declaration
         ~support)
  in
  let type_members group view ~aliases =
    let open State.Syntax in
    let* members =
      State.all view.view_binding.expected.signature_types
        ~f:(fun (member_name, declaration) ->
          if Generic_type_families.transparent declaration then State.return None
          else if
            aliases
            && (Option.is_some group.Generic_modules.world
               || Option.is_some declaration.Typedtree.typ_manifest)
          then State.return None
          else
            let at = declaration.Typedtree.typ_loc in
            let l = loc at in
            let stem =
              List.Assoc.find_exn group.Generic_modules.types member_name
                ~equal:String.equal
            in
            match declaration.Typedtree.typ_manifest with
            | None when Generic_type_families.arity declaration > 0 ->
                if aliases then
                  let forwarding =
                    Option.bind
                      (Datatypes.find view.view_types
                         (Subst.type_path view.view_binding.parameter_substitution
                            (Path.Pdot (view.view_binding.actual_path, member_name))))
                      ~f:(fun data ->
                        Option.bind data.family ~f:(fun family ->
                            Option.some_if
                              (String.equal family.member "Carrier"
                              && String.equal family.dictionary "Self"
                              && Option.is_none family.argument_projection)
                              family.worker))
                  in
                  begin match forwarding with
                  | Some target ->
                      State.return
                        (Some
                           (R.Member.alias ~loc:l (ident ~loc:l stem)
                              (qualified_name ~loc:l target)))
                  | None ->
                      let checked =
                        List.find_exn checked_modules ~f:(fun checked ->
                            phys_equal checked.Checked_modules.binding view.view_binding)
                      in
                      let owner = String.split checked.name ~on:'.' in
                      let+ member =
                        make_type_constructor_factory ~owner ~types:view.view_types
                          ~name:stem declaration
                      in
                      Some member
                  end
                else
                  let target =
                    Option.value_map group.world
                      ~default:
                        (Generic_type_families.interface_name
                           (Generic_type_families.arity declaration))
                      ~f:(fun world -> world ^ "." ^ stem)
                  in
                  State.return
                    (Some
                       (match group.world with
                       | None ->
                           R.Member.instance ~loc:l (ident ~loc:l stem)
                             (qualified_name ~loc:l target)
                       | Some _ ->
                           R.Member.alias ~loc:l (ident ~loc:l stem)
                             (qualified_name ~loc:l target)))
            | None ->
                let interface = qualified_name ~loc:l Prelude.value_interface in
                if aliases then
                  let source_type = Ctype.newconstr (Path.Pident declaration.typ_id) [] in
                  begin match Datatypes.dictionary_name view.view_types source_type with
                  | Some dictionary ->
                      State.return
                        (Some
                           (R.Member.alias ~loc:l (ident ~loc:l stem)
                              (qualified_name ~loc:l dictionary)))
                  | None ->
                      State.of_result
                        (unsupported at
                           "A canonical source-value dictionary for this type")
                  end
                else
                  State.return
                    (Some
                       (match group.Generic_modules.world with
                       | None -> R.Member.instance ~loc:l (ident ~loc:l stem) interface
                       | Some world ->
                           R.Member.alias ~loc:l (ident ~loc:l stem)
                             (qualified_name ~loc:l (world ^ "." ^ stem))))
            | Some manifest ->
                let+ definition =
                  State.of_result
                    (match group.Generic_modules.world with
                    | Some world ->
                        Ok
                          (R.Type.named ~loc:l
                             (R.Name.make ~loc:l ~path:[ world ] stem)
                             [])
                    | None -> Datatypes.typ view.view_types ~at manifest.ctyp_type)
                in
                Some (R.Member.type_ ~loc:l (ident ~loc:l stem) (Some definition)))
    in
    State.return (List.filter_opt members)
  in

  let ghost_contract_members ?(carrier_interface = fun _ -> None) ~aliases ~implementation
      ~scope ~path ~at signature =
    all signature.Module_inventory.signature_ghost_modules ~f:(fun (member, formal) ->
        let declaration = formal.Module_inventory.ghost_declaration in
        let at = declaration.S.ghost_module_name.pid_loc in
        let l = loc at in
        let* signatures = Proof_library.signatures at in
        let* interface =
          match
            Proof_library.find signatures
              (Proof_library.path_of_qualid declaration.ghost_module_interface)
          with
          | Some interface
            when interface.interface
                 && Proof_library.is_resource_algebra signatures interface ->
              Ok interface
          | Some _ | None ->
              error at "An abstract proof module must name a resource algebra interface"
        in
        let interface_name =
          Option.value (carrier_interface member)
            ~default:(qualified_name ~loc:l (String.concat ~sep:"." interface.path))
        in
        if not aliases then
          Ok (R.Member.instance ~loc:l (ident ~loc:l member) interface_name)
        else
          let wanted =
            Proof_bindings.canonical_owner scoped_proofs (Path.Pdot (path, member))
          in
          match
            List.find all_resources ~f:(fun resource ->
                Source.resource_has_path resource wanted
                || Path.same wanted
                     (Proof_bindings.canonical_owner scoped_proofs
                        resource.Source.resource_path))
          with
          | None -> error at ("The actual module does not declare proof module " ^ member)
          | Some resource ->
              let resource =
                if implementation then resource else resource_view ~scope resource
              in
              if
                not
                  (List.exists resource.resource_interfaces
                     ~f:(List.equal String.equal interface.path))
              then
                error at
                  ("The proof module " ^ member ^ " does not implement "
                  ^ String.concat ~sep:"." interface.path)
              else
                Ok
                  (match carrier_interface member with
                  | None ->
                      R.Member.alias ~loc:l (ident ~loc:l member)
                        (qualified_name ~loc:l resource.resource_backend)
                  | Some typ ->
                      R.Member.checked_view ~loc:l ~typ (ident ~loc:l member)
                        (qualified_name ~loc:l resource.resource_backend)))
  in
  let ghost_module_members ~aliases (binding : Module_inventory.checked_binding) =
    let carrier_interface member =
      Option.bind (Generic_modules.application_for_binding generics binding)
        ~f:(fun (stage, application) ->
          Option.map stage.world ~f:(fun world ->
              let owner = if aliases then application.world else world in
              qualified_name ~loc:(loc binding.site.item_loc)
                (owner ^ "." ^ Generic_modules.algebra_name stage member)))
    in
    ghost_contract_members ~carrier_interface ~aliases ~implementation:false
      ~scope:(Proof_bindings.scope_for_location scoped_proofs binding.site.item_loc)
      ~path:binding.actual_path ~at:binding.site.item_loc binding.expected
  in
  let* _ =
    all inventory.constraints ~f:(fun constraint_ ->
        match
          Option.first_some constraint_.Module_inventory.result_owner constraint_.owner
        with
        | None -> Ok []
        | Some path ->
            ghost_contract_members ~aliases:true ~implementation:true ~scope:None ~path
              ~at:constraint_.at constraint_.signature)
  in
  let* _ =
    all
      (List.filter inventory.bindings ~f:(fun binding ->
           not (Module_inventory.formal_binding inventory binding)))
      ~f:(fun binding -> ghost_module_members ~aliases:true binding)
  in
  let* generic_interfaces, state =
    State.run_from state
    @@ State.all generics ~f:(fun owner ->
        State.all (Generic_modules.parameter_groups owner) ~f:(fun group ->
            let open State.Syntax in
            let view = symbolic_view group (String.split group.interface ~on:'.') in
            let* types = type_members group view ~aliases:false in
            let* resources =
              resource_members ~owner:group.interface
                ~stem:(fun name ->
                  List.Assoc.find_exn group.resources name ~equal:String.equal)
                view ~aliases:false
            in
            let* frozen_fields =
              State.of_result
                (Frozen_parameters.members decls.frozen_parameters
                   ~fields:decls.frozen_fields ~group ~inventory ~types:decls.types
                   ~binding:view.view_binding ~aliases:false ())
            in
            let* ghost_modules =
              State.of_result
                (ghost_module_members ~aliases:false group.representative.argument)
            in
            let* operations =
              State.all checked_operations ~f:(fun operation ->
                  if
                    not
                      (Module_inventory.same_binding operation.operation_binding
                         group.representative.argument)
                  then State.return []
                  else
                    let* ctx, _, _, _, prepared =
                      prepare_view_operation ~abstract:true
                        ~primitive_namespace:(String.split group.interface ~on:'.')
                        view operation
                    in
                    let* prefix = operation_logical_member ctx operation prepared () in
                    operation_module ~abstract:true ~prefix ctx operation
                      (prepared_member ~at:operation.operation_signature.site.item_loc
                         ~name:operation.operation_member None prepared))
            in
            let* requests, dictionaries, instances =
              State.gets (fun (state : State.state) ->
                  ( state.tables.domains,
                    state.tables.dictionaries,
                    state.tables.function_instances ))
            in
            let* domains =
              State.of_result
                (Result.all
                   (List.map requests ~f:(fun request ->
                        Datatypes.domain_members request.domain_types
                          [ request.domain_type ])
                   @ List.map dictionaries ~f:(fun request ->
                       Datatypes.domain_members ~dictionaries:true request.domain_types
                         [ request.domain_type ])))
            in
            let namespace = String.split group.interface ~on:'.' in
            let domains =
              List.concat domains |> Datatypes.unique_domain_members
              |> List.filter_map ~f:(fun (qualified, member) ->
                  Option.some_if
                    (List.equal String.equal (Qualified_name.of_string qualified).path
                       namespace)
                    member)
            in
            let l = loc group.representative.argument.site.item_loc in
            let instances =
              List.filter_map instances ~f:(fun instance ->
                  Option.some_if
                    (List.equal String.equal instance.instance_namespace namespace)
                    (Value_instances.member ~loc:l instance))
            in
            let carriers =
              Option.value_map group.world ~default:[] ~f:(fun world ->
                  List.map group.representative.argument.expected.signature_ghost_modules
                    ~f:(fun (member, _) ->
                      R.Member.module_ ~loc:l ~interface:true
                        ~implements:
                          [ (qualified_name ~loc:l "Library.ResourceAlgebra", []) ]
                        (ident ~loc:l (Generic_modules.algebra_name group member))
                        [
                          R.Member.type_ ~loc:l ~rep:true (ident ~loc:l "T")
                            (Some
                               (R.Type.named ~loc:l
                                  (qualified_name ~loc:l
                                     (world ^ "."
                                     ^ Generic_modules.carrier_name group member))
                                  []));
                        ]))
            in
            State.return
              (carriers
              @ [
                  R.Member.module_ ~loc:l ~interface:true
                    (ident ~loc:l (Qualified_name.of_string group.interface).name)
                    (types @ domains @ resources @ frozen_fields @ ghost_modules
                   @ instances @ List.concat operations);
                ])))
  in
  let generic_interfaces = List.map generic_interfaces ~f:List.concat in
  let* checked_module_members, state =
    State.run_from state
    @@ State.all checked_modules ~f:(fun view ->
        if Module_inventory.formal_binding inventory view.Checked_modules.binding then
          State.return []
        else
          let open State.Syntax in
          let at = view.Checked_modules.binding.site.item_loc in
          let l = loc at in
          let members =
            List.filter adapter_members ~f:(fun (operation, _, _, _, _) ->
                phys_equal operation.operation_binding view.binding)
          in
          match view.target with
          | Some target ->
              State.return
                [
                  R.Member.checked_view ~loc:l
                    ~typ:(qualified_name ~loc:l view.interface)
                    (ident ~loc:l (Qualified_name.of_string view.name).name)
                    (name ~loc:l target);
                ]
          | None ->
              let* prefix, aliases =
                match Generic_modules.application_for_binding generics view.binding with
                | None ->
                    let concrete =
                      List.find_exn checked_views ~f:(fun checked ->
                          phys_equal checked.view_binding view.binding)
                    in
                    let abstract = owned_view concrete view.interface in
                    let* resources =
                      resource_members ~owner:view.interface ~stem:Fn.id concrete
                        ~aliases:false
                    in
                    let* aliases =
                      resource_members ~owner:view.name ~stem:Fn.id concrete ~aliases:true
                    in
                    let* declarations =
                      State.all members ~f:(fun (operation, _, _, _, _) ->
                          let* ctx, _, _, _, prepared =
                            prepare_view_operation ~abstract:true
                              ~primitive_namespace:(String.split view.interface ~on:'.')
                              abstract operation
                          in
                          let* prefix =
                            operation_logical_member ctx operation prepared ()
                          in
                          operation_module ~abstract:true ~prefix ctx operation
                            (prepared_member
                               ~at:operation.operation_signature.site.item_loc
                               ~name:operation.operation_member None prepared))
                    in
                    let* support =
                      worker_support
                        ~namespace:(String.split view.interface ~on:'.')
                        ~at ()
                    in
                    State.return
                      ( [
                          R.Member.module_ ~loc:l ~interface:true
                            (ident ~loc:l view.interface)
                            (support @ resources @ List.concat declarations);
                        ],
                        aliases )
                | Some (group, _) ->
                    let concrete =
                      List.find_exn checked_views ~f:(fun checked ->
                          phys_equal checked.view_binding view.binding)
                    in
                    let* types = type_members group concrete ~aliases:true in
                    let* resources =
                      resource_members ~owner:view.name
                        ~stem:(fun name ->
                          List.Assoc.find_exn group.resources name ~equal:String.equal)
                        concrete ~aliases:true
                    in
                    let* frozen_fields =
                      State.of_result
                        (Frozen_parameters.members decls.frozen_parameters
                           ~fields:decls.frozen_fields ~group ~inventory
                           ~types:decls.types
                           ~context:
                             (Module_context.for_location scopes.module_contexts at)
                           ~binding:view.binding ~aliases:true ())
                    in
                    let* ghost_modules =
                      State.of_result (ghost_module_members ~aliases:true view.binding)
                    in
                    let+ support =
                      worker_support ~namespace:(String.split view.name ~on:'.') ~at ()
                    in
                    ([], types @ support @ resources @ frozen_fields @ ghost_modules)
              in
              let* members =
                State.all members ~f:(fun (operation, ctx, _, member, prefix) ->
                    operation_module ~abstract:false ~inherited:view.interface ~prefix ctx
                      operation member)
              in
              State.return
                (prefix
                @ [
                    R.Member.module_ ~loc:l
                      ~implements:[ (qualified_name ~loc:l view.interface, []) ]
                      (ident ~loc:l (Qualified_name.of_string view.name).name)
                      (aliases @ List.concat members);
                  ]))
  in
  let* type_constructor_factories, state =
    State.run_from state
    @@
    let open State.Syntax in
    let+ groups =
      State.all generics ~f:(fun group ->
          match group.Generic_modules.world with
          | None -> State.return []
          | Some _ ->
              let+ applications =
                State.all group.applications ~f:(fun application ->
                    let canonical =
                      List.find_exn group.applications ~f:(fun other ->
                          Path.same other.source.identity application.source.identity)
                    in
                    if not (phys_equal canonical application) then State.return []
                    else
                      let+ stages =
                        State.all
                          (List.zip_exn
                             (Generic_modules.parameter_groups group)
                             application.source.parameters)
                          ~f:(fun (stage, parameter) ->
                            let+ declarations =
                              State.all
                                parameter.Module_inventory.argument.expected
                                  .signature_types ~f:(fun (member, declaration) ->
                                  if
                                    Generic_type_families.transparent declaration
                                    || Option.is_some declaration.Typedtree.typ_manifest
                                    || Generic_type_families.arity declaration = 0
                                  then State.return []
                                  else
                                    let stem =
                                      List.Assoc.find_exn stage.Generic_modules.types
                                        member ~equal:String.equal
                                    in
                                    let name =
                                      Generic_type_families.factory_name
                                        ~world:canonical.world ~member:stem
                                    in
                                    let types =
                                      checked_raw_types types parameter.argument
                                    in
                                    let+ factory =
                                      make_type_constructor_factory ~owner:[] ~types ~name
                                        declaration
                                    in
                                    [ (application.source.argument, [ factory ]) ])
                            in
                            List.concat declarations)
                      in
                      List.concat stages)
              in
              List.concat applications)
    in
    List.concat groups
  in
  let polymorphic_registry destination =
    let current_groups = Module_context.groups destination in
    let namespace =
      Module_context.namespace
        (match destination with
        | Module_context.Function_worker (_, parent)
        | Module_context.Proof_worker (_, parent) ->
            parent
        | Flat | Worker _ -> destination)
    in
    let stages = List.concat_map current_groups ~f:Generic_modules.parameter_groups in
    let checked =
      List.concat_map checked_operations ~f:(fun operation ->
          Option.value_map operation.operation_worker ~default:[] ~f:(fun worker ->
              let name =
                match
                  List.find stages ~f:(fun stage ->
                      Module_inventory.same_binding operation.operation_binding
                        stage.representative.argument)
                with
                | None -> worker.name
                | Some stage ->
                    String.concat ~sep:"."
                      (namespace
                      @ [ stage.parameter; (Qualified_name.of_string worker.name).name ])
              in
              List.map operation.operation_paths ~f:(fun path ->
                  let source =
                    match path with
                    | Path.Pdot (parent, _) ->
                        checked_type_substitution operation.operation_binding parent
                    | _ -> Subst.identity
                  in
                  let components =
                    Compiler_types.map_group
                      (worker.scheme.typ :: worker.scheme.variables) ~f:(fun typ ->
                        Subst.type_expr source
                          (Subst.type_expr operation.operation_signature.substitution typ))
                  in
                  ( path,
                    {
                      worker with
                      name;
                      scheme =
                        {
                          typ = List.hd_exn components;
                          variables = List.tl_exn components;
                        };
                    } ))))
    in
    Path_bindings.of_list
      (library_registry.entries
      @ List.concat_map funcs ~f:(fun candidate ->
          let worker =
            Program_declarations.applied_function_worker ~generics ~polymorphic_functions
              ~groups:current_groups ~canonical:(canonical_member shared) candidate
          in
          Option.value_map worker ~default:[] ~f:(fun worker ->
              List.map candidate.paths ~f:(fun path -> (path, worker))))
      @ checked)
  in
  (* The checks that the actions keep the histories' orders. *)
  let* action_check_lists, state =
    State.run_from state
    @@ State.all structures ~f:(fun st ->
        let types =
          Option.value_map st.generic ~default:types ~f:(fun worker ->
              Generic_parameters.types worker types)
        in
        let preds, spec_funcs, proof_support =
          proof_context_for ~preds ~spec_funcs ~proof_support st.invariant
        in
        let ctx =
          spec_context types
            ~shared:(shared_for_proof st.invariant)
            ~ocaml_env:st.environment ~preds ~spec_funcs ~proof_support
            ~primitive_namespace:
              (Option.value_map st.generic
                 ~default:(declaration_context st.invariant).namespace ~f:(fun worker ->
                   String.split worker.name ~on:'.'))
            ~generic_predicates ()
        in
        State.map
          (State.in_procedure (action_checks ctx st))
          ~f:(fun members -> (st, members)))
  in
  let* pending_member_lists, state =
    State.run_from state
    @@ State.all structures ~f:(fun st ->
        let types =
          Option.value_map st.generic ~default:types ~f:(fun worker ->
              Generic_parameters.types worker types)
        in
        let members =
          State.all st.pendings ~f:(fun p ->
              match List.find funcs ~f:(fun f -> Ident.same f.id p.helped) with
              | Some helped ->
                  let preds, spec_funcs, proof_support =
                    ( st.context.declaration_predicates,
                      st.context.declaration_functions,
                      st.context.declaration_support )
                  in
                  let helped_declaration =
                    match (declaration_context st.invariant).worker with
                    | None -> helped.scheme_type
                    | Some plan ->
                        Subst.type_expr
                          (Generic_proofs.source_projection plan)
                          helped.scheme_type
                  in
                  State.in_procedure
                    (pending_members
                       (spec_context types
                          ~shared:(shared_for_proof st.invariant)
                          ~ocaml_env:st.environment ~preds ~spec_funcs ~proof_support
                          ~primitive_namespace:
                            (Option.value_map st.generic
                               ~default:(declaration_context st.invariant).namespace
                               ~f:(fun worker -> String.split worker.name ~on:'.'))
                          ~polymorphic_functions:
                            (polymorphic_registry (owner_destination st.invariant))
                          ~generic_predicates ())
                       st p helped ~helped_declaration
                       ~helped_proc:
                         (match owner_destination st.invariant with
                         | Module_context.Flat -> proc_name helped
                         | Module_context.Worker _ | Module_context.Function_worker _
                         | Module_context.Proof_worker _ ->
                             body_proc_name helped))
              | None ->
                  State.of_result
                    (error st.at
                       (Printf.sprintf "There is no function %s to help"
                          (Ident.name p.helped))))
        in
        State.map members ~f:(fun members -> (st, List.concat members)))
  in
  let* pred_members, state =
    State.run_from state
    @@ State.all predicates ~f:(fun (at, p, def, param_types) ->
        let preds, spec_funcs, proof_support =
          proof_context_for ~preds ~spec_funcs ~proof_support p.pred_name.pid_str
        in
        let worker = Generic_predicates.find generic_predicates p.pred_name.pid_str in
        let types =
          Option.value_map worker ~default:types ~f:(fun worker ->
              Generic_predicates.types worker types)
        in
        let declaration_name =
          match worker with
          | Some worker -> Some (Generic_predicates.member worker)
          | None -> definition_member_name p.pred_name.pid_str
        in
        let primitive_namespace =
          Option.value_map worker
            ~default:(declaration_context p.pred_name.pid_str).namespace ~f:(fun worker ->
              String.split worker.name ~on:'.')
        in
        predicate types
          ~shared:(shared_for_proof p.pred_name.pid_str)
          ~ocaml_env:(declaration_environment p.pred_name.pid_str)
          ~preds ~spec_funcs ~proof_support ?declaration_name ~generic_predicates
          ~primitive_namespace
          ~polymorphic_functions:
            (polymorphic_registry (declaration_context p.pred_name.pid_str).destination)
          ~at ~structures p def param_types)
  in
  (* A library's predicate definitions, as its clients read them. *)
  let* library_bodies =
    all library_preds ~f:(fun ((lib : Library_modules.t), (p : S.predicate), _) ->
        match p.pred_body with
        | None -> Ok []
        | Some body ->
            let* environment = Library_modules.environment source lib in
            let qualify =
              Program_items.for_callers source lib ~environment:Env.empty
                ~scheme:Predef.type_unit ~at:p.pred_name.pid_loc
            in
            let definition =
              List.hd_exn (qualify { S.empty_contract with requires = [ body ] }).requires
            in
            let entry =
              {
                definition;
                inline = p.pred_inline;
                openable = false;
                environment;
                project_type = Subst.type_expr lib.projection;
              }
            in
            Ok
              [
                (lib.source_name ^ "." ^ p.pred_name.pid_str, entry);
                (lib.library_name ^ "." ^ p.pred_name.pid_str, entry);
              ])
  in
  let predicate_bodies =
    List.concat library_bodies
    @ List.filter_map predicates ~f:(fun (_, p, definition, _) ->
        match definition with
        | (Body body | Direct_invariant body)
          when Option.is_none (scoped_binding p.pred_name.pid_str) ->
            Some
              ( p.S.pred_name.pid_str,
                {
                  definition = body;
                  inline = p.pred_inline;
                  openable =
                    (match definition with Direct_invariant _ -> true | _ -> false);
                  environment = ocaml_env;
                  project_type = Fn.id;
                } )
        | Body _ | Direct_invariant _ -> None
        | Abstract | Invariant _ | View _ -> None)
    @ List.filter_map scoped_proofs.bindings ~f:(fun binding ->
        match binding.kind with
        | Predicate (predicate, Plain body)
          when binding.exported && not (Proof_bindings.opaque scoped_proofs binding) ->
            Some
              ( binding.public_key,
                {
                  definition = body;
                  inline = predicate.pred_inline;
                  openable = false;
                  environment = binding.environment;
                  project_type = Proof_bindings.public_type scoped_proofs;
                } )
        | _ -> None)
  in
  let body_contexts ?at scope =
    let owners = context_owners at in
    let environment =
      Option.value_map scope ~default:source.env ~f:(fun scope ->
          Source.annotation_env source scope.Proof_scopes.environment)
    in
    let project = Proof_bindings.context_type scoped_proofs ~environment in
    let predicate_bodies =
      List.filter_map scoped_proofs.bindings ~f:(fun binding ->
          match binding.kind with
          | Predicate (predicate, Plain body)
            when Proof_bindings.visible scoped_proofs ~scope binding
                 && not (Proof_bindings.opaque_at scoped_proofs ~scope binding) ->
              Some
                ( binding.public_key,
                  {
                    definition = body;
                    inline = predicate.pred_inline;
                    openable = false;
                    environment = binding.environment;
                    project_type = Proof_bindings.public_type scoped_proofs;
                  } )
          | _ -> None)
      @ predicate_bodies
    in
    let predicate_bodies =
      List.map predicate_bodies ~f:(fun (key, body) ->
          (key, { body with project_type = (fun ty -> project (body.project_type ty)) }))
    in
    let predicate_bodies =
      List.filter_map scoped_proofs.applications ~f:(fun view ->
          match view.source.kind with
          | Predicate (predicate, Plain body)
            when Proof_bindings.application_visible ~owners scoped_proofs ~scope view
                 && not
                      (Proof_bindings.application_opaque ~owners scoped_proofs ~scope view)
            ->
              Some
                ( view.key,
                  {
                    definition = body;
                    inline = predicate.pred_inline;
                    openable = false;
                    environment = view.source.environment;
                    project_type = (fun ty -> project (view.project_type ty));
                  } )
          | _ -> None)
      @ predicate_bodies
    in
    List.filter_map (Proof_bindings.private_bindings scoped_proofs ~scope)
      ~f:(fun binding ->
        match binding.kind with
        | Predicate (predicate, Plain body) ->
            Some
              ( binding.backend,
                {
                  definition = body;
                  inline = predicate.pred_inline;
                  openable = false;
                  environment = binding.environment;
                  project_type = Fn.id;
                } )
        | _ -> None)
    @ predicate_bodies
  in
  let module_lemmas context ~project lemmas =
    List.map lemmas ~f:(fun (key, signature) ->
        let backend =
          match scoped_binding signature.lemma_raven with
          | Some binding when Module_context.contains context binding ->
              Module_context.member context binding.backend
          | _ -> signature.lemma_raven
        in
        ( key,
          {
            signature with
            lemma_raven = backend;
            lemma_inputs = List.map signature.lemma_inputs ~f:project;
            lemma_outputs = List.map signature.lemma_outputs ~f:project;
          } ))
  in
  let callable_worker key = Generic_parameters.find proofs.generic_callables key in
  let callable_namespace key =
    Option.value_map (callable_worker key) ~default:(declaration_context key).namespace
      ~f:(fun worker -> String.split worker.name ~on:'.')
  in
  let callable_member key =
    Option.map (callable_worker key) ~f:Generic_parameters.member |> fun generic ->
    Option.first_some generic (definition_member_name key)
  in
  let* lemma_members, state =
    State.run_from state
    @@ State.all lemma_declarations ~f:(fun declaration ->
        let open State.Syntax in
        let declaration_name = (Proof_scopes.name declaration).pid_str in
        let scope = declaration_scope declaration_name in
        let preds, spec_funcs, proof_support =
          proof_context_for ~preds ~spec_funcs ~proof_support declaration_name
        in
        let lemmas = lemma_context scope in
        let lemmas =
          module_lemmas (declaration_context declaration_name) ~project:Fn.id lemmas
        in
        let* declaration, lemmas, preds, spec_funcs =
          match
            ( declaration,
              scoped_binding declaration_name,
              callable_worker declaration_name )
          with
          | S.Proof_lemma lemma, Some binding, Some worker ->
              begin match
                Program_scopes.definition_resource ~source binding.entry.scope
              with
              | Some resource when Program_scopes.resource_has_required_lemma resource ->
                  begin match
                    ( Generic_assets.resource_worker resource,
                      scopes.implementation resource )
                  with
                  | Some family, Some implementation ->
                      let* signature =
                        State.of_result
                          (Report.expect ~at:lemma.lemma_name.pid_loc
                             "The resource lemma signature"
                             (List.Assoc.find lemmas declaration_name ~equal:String.equal))
                      in
                      let target = Fresh_names.fresh "resource_lemma" in
                      let* variables =
                        State.of_result
                          (Generic_assets.infer_protected_arguments ~types
                             ~environment:(declaration_environment declaration_name)
                             ~at:lemma.lemma_name.pid_loc proof_support.resources resource
                             worker.parameters)
                      in
                      let context_types = Generic_parameters.types worker types in
                      let ctx =
                        Proof_declarations.spec_context context_types ~shared
                          ~ocaml_env:(declaration_environment declaration_name)
                          ~preds ~spec_funcs
                          ~primitive_namespace:(callable_namespace declaration_name)
                          ~proof_support ~generic_predicates ()
                      in
                      let* instance =
                        if
                          String.equal family.name
                            (String.concat ~sep:"." (callable_namespace declaration_name))
                        then State.return family.name
                        else
                          State.value_instance ctx ~at:lemma.lemma_name.pid_loc
                            ~target:family.name ~arguments:variables
                      in
                      let project target =
                        if String.is_prefix target ~prefix:(implementation ^ ".") then
                          instance ^ "." ^ target
                        else target
                      in
                      let preds =
                        List.map preds ~f:(fun (key, (target, parameters)) ->
                            (key, (project target, parameters)))
                      in
                      let spec_funcs =
                        List.map spec_funcs ~f:(fun (key, target) ->
                            (key, project target))
                      in
                      let signature =
                        {
                          signature with
                          lemma_raven =
                            instance ^ "." ^ implementation ^ "."
                            ^ binding.entry.name.pid_str;
                          lemma_generic = None;
                        }
                      in
                      let at = lemma.lemma_name.pid_loc in
                      let term term_desc = { S.term_desc; term_loc = at } in
                      let variable id = term (S.Tvar (S.Qid id)) in
                      let call =
                        List.fold lemma.lemma_params
                          ~init:(variable (S.mk_id ~loc:at target))
                          ~f:(fun call (id, _) -> term (S.Tapply (call, variable id)))
                      in
                      State.return
                        ( S.Proof_lemma
                            {
                              lemma with
                              lemma_body =
                                { S.proof_desc = S.Proof_value call; proof_loc = at };
                            },
                          (target, signature) :: lemmas,
                          preds,
                          spec_funcs )
                  | _ -> State.return (declaration, lemmas, preds, spec_funcs)
                  end
              | _ -> State.return (declaration, lemmas, preds, spec_funcs)
              end
          | _ -> State.return (declaration, lemmas, preds, spec_funcs)
        in
        proof_lemma types ~shared
          ~polymorphic_functions:
            (polymorphic_registry (declaration_context declaration_name).destination)
          ~primitive_namespace:(callable_namespace declaration_name)
          ~generic_predicates
          ~ocaml_env:(declaration_environment declaration_name)
          ~preds ~spec_funcs ~proof_lemmas:lemmas ~proof_support
          ~predicate_bodies:(body_contexts scope)
          ?member_name:(callable_member declaration_name)
          declaration)
  in
  let* logical_members, state =
    State.run_from state
    @@ State.all
         (List.mapi logical_declarations ~f:(fun i declaration -> (i, declaration)))
         ~f:(fun (i, declaration) ->
           let declaration_name = (Proof_scopes.name declaration).pid_str in
           let scope = declaration_scope declaration_name in
           let preds, spec_funcs, proof_support =
             proof_context_for ~preds ~spec_funcs ~proof_support declaration_name
           in
           let previous =
             List.map (List.take logical_declarations i) ~f:(fun declaration ->
                 (Proof_scopes.name declaration).pid_str)
           in
           let previous =
             match declaration with
             | S.Proof_function { function_recursive = true; _ } ->
                 declaration_name :: previous
             | _ -> previous
           in
           let implementation_key backend =
             Option.value
               (List.find_map scoped_proofs.bindings ~f:(fun binding ->
                    Option.some_if
                      (Option.equal String.equal (definition_target binding)
                         (Some backend))
                      binding.backend))
               ~default:
                 (Option.value
                    (List.find_map scoped_proofs.applications ~f:(fun view ->
                         Option.some_if
                           (String.equal view.backend backend)
                           view.source.backend))
                    ~default:
                      (Option.value
                         (List.find_map scoped_proofs.bindings ~f:(fun binding ->
                              Option.bind (proof_worker binding.backend) ~f:(fun plan ->
                                  Option.some_if
                                    (String.equal
                                       (Generic_proofs.member plan binding.backend)
                                       backend)
                                    binding.backend)))
                         ~default:backend))
           in
           let available signature =
             List.mem previous
               (implementation_key signature.lemma_raven)
               ~equal:String.equal
           in
           let logical_functions =
             List.filter proof_support.logical_functions ~f:(fun (_, signature) ->
                 available signature)
           in
           let spec_funcs =
             List.filter spec_funcs ~f:(fun (key, _) ->
                 match
                   List.Assoc.find proof_support.logical_functions key ~equal:String.equal
                 with
                 | None -> true
                 | Some signature -> available signature)
           in
           State.bind
             (State.of_result
             @@
             match declaration with
             | S.Proof_function { function_params; function_body; _ } ->
                 let environment = declaration_environment declaration_name in
                 let bound = List.map function_params ~f:(fun (id, _) -> id.S.pid_str) in
                 Result.all_unit
                   (List.map (term_references bound function_body) ~f:(fun q ->
                        let key =
                          Option.value
                            (Proof_bindings.resolve scoped_proofs ~scope ~environment q)
                            ~default:(qualid_key q)
                        in
                        let key =
                          Option.value
                            (Proof_bindings.canonical_key scoped_proofs key)
                            ~default:key
                        in
                        if
                          List.Assoc.mem all_logical_functions key ~equal:String.equal
                          && not (List.mem previous key ~equal:String.equal)
                        then
                          error (S.qualid_loc q)
                            "A logical function can only call earlier logical definitions"
                        else Ok ()))
             | _ -> Ok ())
             ~f:(fun () ->
               let at =
                 match declaration with
                 | S.Proof_function { function_name; _ } -> function_name.pid_loc
                 | _ -> Location.none
               in
               State.bind
                 (State.of_result
                    (Report.expect ~at
                       ("The signature of logical function " ^ declaration_name)
                       (List.Assoc.find all_logical_functions declaration_name
                          ~equal:String.equal)))
                 ~f:(fun signature ->
                   proof_function types ~shared
                     ~closure:
                       (Closure_specs.is_describes declaration_name
                       || List.exists scopes.source.closure_specs ~f:(fun spec ->
                           String.equal spec.S.closure_name.pid_str declaration_name))
                     ~polymorphic_functions:
                       (polymorphic_registry
                          (declaration_context declaration_name).destination)
                     ~signature
                     ~primitive_namespace:(callable_namespace declaration_name)
                     ~generic_predicates
                     ~ocaml_env:(declaration_environment declaration_name)
                     ~preds ~spec_funcs
                     ~proof_support:{ proof_support with logical_functions }
                     ?member_name:(callable_member declaration_name)
                     ~as_value:
                       (match declaration with
                       | S.Proof_function { function_params = []; _ } -> true
                       | _ -> false)
                     declaration)))
  in
  let pure_functions =
    Path_bindings.of_list
      (List.concat_map pure ~f:(fun f ->
           List.map f.paths ~f:(fun path -> (path, pure_name f)))
      @ List.map proof_support.runtime_functions.entries ~f:(fun (path, target) ->
          (path, Qualified_name.to_string target)))
  in
  let* runtime_contexts =
    all runtime_destinations ~f:(fun destination ->
        let groups = Module_context.groups destination in
        let namespace =
          Module_context.namespace
            (match destination with
            | Module_context.Function_worker (_, parent)
            | Module_context.Proof_worker (_, parent) ->
                parent
            | Flat | Worker _ -> destination)
        in
        let* layouts =
          all groups ~f:(fun group ->
              Result_layouts.symbolic layouts group ~owner:(namespace @ [ "Layout" ]))
        in
        let body_types =
          List.concat layouts
          @ List.concat_map groups ~f:(fun group ->
              Generic_modules.worker_types group ~owner:namespace)
          @ types
        in
        let* body_types =
          match destination with
          | Module_context.Function_worker (worker, _) ->
              let* f =
                Report.expect ~at:worker.loc
                  ("The function of worker " ^ worker.name)
                  (List.find funcs ~f:(fun f -> Ident.same worker.id f.id))
              in
              Ok (Program_declarations.function_types polymorphic_functions f body_types)
          | Module_context.Proof_worker (worker, _) ->
              Ok (Generic_predicates.types worker body_types)
          | Flat | Worker _ -> Ok body_types
        in
        let stages = List.concat_map groups ~f:Generic_modules.parameter_groups in
        let predicate_overrides =
          List.filter_map checked_resource_entries ~f:(fun (path, key, _, ts) ->
              match path with
              | Path.Pdot (parent, member) ->
                  List.find_map stages ~f:(fun stage ->
                      if
                        List.mem stage.representative.argument.paths parent
                          ~equal:Path.same
                      then
                        Option.map
                          (List.Assoc.find stage.resources member ~equal:String.equal)
                          ~f:(fun stem ->
                            ( key,
                              ( String.concat ~sep:"."
                                  (namespace @ [ stage.parameter; stem ]),
                                ts ) ))
                      else None)
              | _ -> None)
        in
        let representatives =
          List.filter funcs ~f:(fun f ->
              (Option.is_some f.lexical_owner
              && Option.is_some
                   (Program_declarations.enclosing_worker polymorphic_functions f)
              &&
              match body_owner f with
              | Some (_, false) -> false
              | Some (_, true) | None -> true)
              || List.exists groups ~f:(fun group ->
                  match body_owner f with
                  | Some (owner, true) -> phys_equal group owner
                  | Some (_, false) | None -> false))
        in
        let map_functions ?(only_pure = false) initial target =
          let selected =
            if only_pure then List.filter representatives ~f:is_pure else representatives
          in
          List.fold selected ~init:initial ~f:(fun mappings f ->
              List.fold f.paths ~init:mappings ~f:(fun mappings path ->
                  Path_bindings.add mappings path (target f)))
        in
        let body_functions = map_functions functions body_proc_name in
        let body_functions =
          List.fold checked_operations ~init:body_functions ~f:(fun mappings operation ->
              match
                List.find stages ~f:(fun stage ->
                    Module_inventory.same_binding operation.operation_binding
                      stage.representative.argument)
              with
              | None -> mappings
              | Some stage ->
                  List.fold operation.operation_paths ~init:mappings
                    ~f:(fun mappings path ->
                      Path_bindings.add mappings path
                        (String.concat ~sep:"."
                           (namespace @ [ stage.parameter; operation.operation_member ]))))
        in
        let formal_pure initial convert =
          List.fold checked_operations ~init:initial ~f:(fun mappings operation ->
              if not (pure_operation operation) then mappings
              else
                match
                  List.find stages ~f:(fun stage ->
                      Module_inventory.same_binding operation.operation_binding
                        stage.representative.argument)
                with
                | None -> mappings
                | Some stage ->
                    List.fold operation.operation_paths ~init:mappings
                      ~f:(fun mappings path ->
                        let target =
                          String.concat ~sep:"."
                            (namespace
                            @ [
                                stage.parameter;
                                library_pure_name operation.operation_member;
                              ])
                        in
                        Path_bindings.add mappings path (convert target)))
        in
        Ok
          ( destination,
            {
              body_types;
              predicate_overrides;
              calls = body_functions;
              pure_calls =
                formal_pure
                  (map_functions ~only_pure:true pure_functions body_pure_name)
                  Fn.id;
              representatives;
              logical_calls =
                formal_pure
                  (map_functions ~only_pure:true proof_support.runtime_functions
                     body_pure_reference)
                  Qualified_name.of_string;
            } ))
  in
  let polymorphic_registries =
    if
      List.is_empty polymorphic_functions
      && List.for_all checked_operations ~f:(fun operation ->
          Option.is_none operation.operation_worker)
    then []
    else
      List.map runtime_destinations ~f:(fun destination ->
          (destination, polymorphic_registry destination))
  in
  let body_polymorphic_registry f =
    Option.value
      (List.Assoc.find polymorphic_registries (body_destination f)
         ~equal:Module_context.same_destination)
      ~default:Path_bindings.empty
  in
  let body_context f =
    let context = body_module_context f in
    let preds, spec_funcs, proof_support =
      module_context context ~projection:context.projection
        (proof_context ~current_procedure:(proc_name f) ~at:f.loc (Some context.scope)
           preds spec_funcs proof_support)
    in
    let plan =
      List.Assoc.find_exn runtime_contexts (body_destination f)
        ~equal:Module_context.same_destination
    in
    let body_spec_funcs =
      List.map spec_funcs ~f:(fun (source, target) ->
          let target =
            match List.Assoc.find plan.predicate_overrides source ~equal:String.equal with
            | Some (target, _) -> target
            | None ->
                Option.value_map
                  (List.find plan.representatives ~f:(fun f ->
                       String.equal target (pure_name f)))
                  ~default:target ~f:body_pure_name
          in
          (source, target))
    in
    let body_proof_support =
      { proof_support with runtime_functions = plan.logical_calls }
    in
    ( Program_declarations.function_types polymorphic_functions f plan.body_types,
      plan.predicate_overrides @ preds,
      plan.calls,
      plan.pure_calls,
      body_spec_funcs,
      body_proof_support )
  in
  let body_primitive_namespace f = Module_context.namespace (body_destination f) in
  let body_environment f =
    let context = body_module_context f in
    let* environment =
      List.fold_result (Module_context.parameter_pairs context) ~init:f.environment
        ~f:(fun environment (original, target) ->
          Source.project_ghost_parameter source ~original ~target environment)
    in
    let environment = Source.annotation_env ~at:f.loc source environment in
    let environment =
      List.fold (Module_context.runtime_pairs context) ~init:environment
        ~f:(fun environment (original, target) ->
          let declaration =
            {
              original.Typedtree.typ_type with
              type_kind = Types.Type_abstract Types.Definition;
              type_manifest =
                Some
                  (Ctype.newconstr (Path.Pident target.typ_id)
                     original.typ_type.type_params
                  |> Compiler_types.scheme_structure);
              type_private = Asttypes.Public;
            }
          in
          Env.add_type ~check:false original.typ_id declaration environment)
    in
    Ok environment
  in
  let* pure_funcs, state =
    State.run_from state
    @@ State.all pure ~f:(fun f ->
        let open State.Syntax in
        match body_owner f with
        | Some (_, false) -> State.return None
        | _ ->
            let* environment = State.of_result (body_environment f) in
            let f = { f with environment } in
            (* With proof code, its procedure proves the contract that its function then
               assumes; a recursive one's variant shows that the function terminates. *)
            let proved = Program_items.has_proof_code annotations f in
            let* () =
              if not proved then State.return ()
              else
                let* recursive = State.of_result (Program_items.recursive funcs f) in
                State.of_result
                  (Variants.require ~what:"pure function with proof code" ~recursive
                     ~at:f.name_loc
                     (Option.value_map f.contract ~default:[] ~f:(fun c -> c.S.variant)))
            in
            let data, predicates, _, pure_functions, spec_funcs, proof_support =
              body_context f
            in
            let* generic_predicates =
              State.of_result
                (resource_generics ~types:data ~inputs:proof_support.predicate_inputs
                   ~workers:generic_predicates
                   (checked_predicates predicates))
            in
            let declaration_name =
              Module_context.local_name (body_destination f) (body_pure_name f)
            in
            let primitive_namespace = body_primitive_namespace f in
            let+ member =
              func data ~shared:(body_shared f) ~ocaml_env:f.environment ~preds:predicates
                ~funcs:pure_functions ~spec_funcs ~proof_support ~declaration_name
                ~primitive_namespace ~polymorphic_functions:(body_polymorphic_registry f)
                ~lifted ~generic_predicates
                ?current_polymorphic:
                  (Program_declarations.enclosing_worker polymorphic_functions f)
                f
            in
            let member = R.Member.callable member in
            Some (f, if proved then R.Member.free member else member))
  in
  (* The procedures that may raise, with what they may raise. *)
  let translated =
    List.filter_map funcs ~f:(fun f ->
        match body_owner f with
        | Some (_, false) -> None
        | _ ->
            let _, _, functions, _, _, _ = body_context f in
            Some (proc_name f, f, functions))
  in
  let resolve name path =
    Option.bind
      (List.find translated ~f:(fun (n, _, _) -> String.equal n name))
      ~f:(fun (_, _, functions) -> resolved_call functions (library_calls libraries) path)
  in
  (* The witness parameter of a function over a witness, with its position and the
     witness's constructors. *)
  let witness_parameter (f : Procedures.func) =
    let ( let* ) value f = Option.bind value ~f in
    match f.universal with
    | Some universal ->
        let* position, _, (data, _), _ =
          Specializations.witness_parameter decls.types f
        in
        Some
          ( position,
            universal.witness,
            List.map data.Datatypes.ctors ~f:(fun c -> c.Datatypes.ocaml) )
    | None -> (
        let* worker = Program_declarations.enclosing_worker polymorphic_functions f in
        let* witness = worker.witness in
        let* () = Option.some_if (Ident.same worker.id f.id) () in
        let* param = List.nth f.params witness.parameter in
        match param.fp_kind with
        | Tparam_pat ({ pat_desc = Tpat_var (id, _, _); _ } as pattern) ->
            let data, _, _, _, _, _ = body_context f in
            Option.map (Witnesses.witness_type data pattern.pat_type)
              ~f:(fun (witness_data, _, _) ->
                ( witness.parameter,
                  id,
                  List.map witness_data.Datatypes.ctors ~f:(fun c -> c.Datatypes.ocaml) ))
        | _ -> None)
  in
  (* The library functions that may raise, by the names calls use, with what their
     contracts declare. *)
  let* library_raising =
    all libraries ~f:(fun lib ->
        let* environment = Library_modules.environment source lib in
        let* contracts = library_contracts lib in
        Ok
          (List.filter_map contracts ~f:(fun (name, (contract, _)) ->
               Option.some_if (raising_contract contract)
                 ( lib.library_name ^ "." ^ name,
                   Exceptions.declared_raises
                     ~resolve:(Exceptions.resolver decls.types environment)
                     contract ))))
    |> Result.map ~f:List.concat
  in
  let* domain_plans =
    if
      List.is_empty decls.tasks
      && not (List.exists funcs ~f:(fun f -> Domain_calls.uses_domain f.body))
    then Ok []
    else
      let tasks = List.map decls.tasks ~f:(Task_facades.signature ~types:decls.types) in
      let* functions =
        all funcs ~f:(fun f ->
            let* environment = body_environment f in
            let* result, names =
              contract_names f
                (Option.bind f.contract ~f:(fun contract -> contract.header))
                (List.length f.params)
            in
            let parameters =
              List.concat_map (List.zip_exn f.params names) ~f:(fun (parameter, name) ->
                  match parameter.Typedtree.fp_kind with
                  | Tparam_pat { pat_desc = Tpat_var (id, _, _); _ } ->
                      [ (Option.value name ~default:(Ident.name id), id) ]
                  | Tparam_pat _ ->
                      List.map (params_bound [ parameter ]) ~f:(fun id ->
                          (Ident.name id, id))
                  | Tparam_optional_default _ -> [])
            in
            let data, predicates, _, _, spec_funcs, proof_support = body_context f in
            let ctx =
              spec_context data ~shared:(body_shared f) ~ocaml_env:environment
                ~preds:predicates ~spec_funcs ~proof_support ~generic_predicates ()
            in
            let var_types =
              List.concat_map (List.zip_exn f.params names) ~f:(fun (parameter, name) ->
                  match parameter.Typedtree.fp_kind with
                  | Tparam_pat pattern ->
                      Option.value_map name ~default:[] ~f:(fun name ->
                          [ (name, pattern.pat_type) ])
                      @ List.map (Typedtree.pat_bound_idents_full pattern)
                          ~f:(fun (id, _, typ, _) -> (Ident.name id, typ))
                  | Tparam_optional_default _ -> [])
            in
            let logical =
              {
                ctx;
                data;
                funcs = spec_funcs;
                vars = [];
                var_types =
                  ((result, f.body.exp_type) :: var_types)
                  @ Option.value_map
                      (List.Assoc.find procedure_signatures (proc_name f)
                         ~equal:String.equal)
                      ~default:[]
                      ~f:(fun signature ->
                        signature.procedure_inputs @ signature.procedure_outputs);
                logical_definition = false;
              }
            in
            let* scheme =
              Polymorphic_functions.discover ~expand:(Datatypes.expand data)
                ~project:(Datatypes.representation_arguments data)
                ~at:f.loc f.scheme_type
            in
            Ok
              ( f.id,
                Domain_calls.
                  {
                    paths = f.paths;
                    parameters;
                    result;
                    contract = f.contract;
                    environment;
                    body = f.body;
                    logical;
                    scheme;
                    arguments =
                      List.map f.params ~f:(fun parameter ->
                          match parameter.Typedtree.fp_kind with
                          | Tparam_pat { pat_desc = Tpat_var (id, _, _); _ } -> Some id
                          | _ -> None);
                  } ))
      in
      all translated ~f:(fun (name, f, _) ->
          let* function_ =
            Report.expect ~at:f.loc "The domain caller's source function"
              (List.Assoc.find functions f.id ~equal:Ident.same)
          in
          let* plan =
            Domain_calls.analyze ~canonical:proofs.proof_support.canonical_path
              ~types:decls.types ~tasks ~functions:(List.map functions ~f:snd) function_
          in
          Ok (name, plan))
  in
  let domain_effect procedure expression =
    Domain_calls.application_raises
      (Option.value
         (List.Assoc.find domain_plans procedure ~equal:String.equal)
         ~default:[])
      expression
  in
  let raising, by_constructor =
    Exceptions.raise_sets ~library:library_raising ~application_raises:domain_effect
      ~key:(Exceptions.key decls.types)
      (List.map translated ~f:(fun (name, f, _) ->
           ( name,
             f.contract,
             f.body,
             Option.map (witness_parameter f) ~f:(fun (_, id, constructors) ->
                 (id, constructors)),
             Exceptions.resolver decls.types f.environment )))
      ~resolve
  in
  (* By the names calls use, and by the procedures' own, as a worker's. *)
  let by_own_names sets =
    sets
    @ List.filter_map translated ~f:(fun (name, f, _) ->
        Option.map (List.Assoc.find sets name ~equal:String.equal) ~f:(fun set ->
            (body_proc_name f, set)))
  in
  let raising = by_own_names raising @ library_raising in
  (* The calls of functions over a witness whose calls wait, which call their universal
     procedures. *)
  let specialized_calls =
    List.map scopes.specialized ~f:(fun (s : Specializations.t) ->
        ( Path.Pident s.original.id :: s.original.paths,
          s.position,
          s.universal.id,
          s.universal.scheme_type,
          s.result ))
  in
  (* A functor body its applications share raises, called through each application, what
     it raises through the representative's, with the exceptions it declares the
     application's own. *)
  let for_applications sets ~rename =
    sets
    @ List.concat_map scopes.generics ~f:(fun (group : Generic_modules.t) ->
        let representative = Generic_modules.representative_context group in
        let shared = Exceptions.shared decls.types group in
        List.concat_map group.applications ~f:(fun application ->
            if phys_equal application representative then []
            else
              let key name =
                Option.value
                  (Option.bind (List.Assoc.find shared name ~equal:String.equal)
                     ~f:(fun constructors ->
                       Option.map
                         (Option.join
                            (List.Assoc.find constructors application ~equal:phys_equal))
                         ~f:(fun c -> c.Datatypes.ocaml)))
                  ~default:name
              in
              List.filter_map sets ~f:(fun (name, set) ->
                  Option.map
                    (String.chop_prefix name ~prefix:(representative.name ^ "."))
                    ~f:(fun member -> (application.name ^ "." ^ member, rename ~key set)))))
  in
  let rename_set ~key = function
    | State.Raises names -> State.Raises (List.map names ~f:key)
    | Raises_any -> Raises_any
  in
  let raising = for_applications raising ~rename:rename_set in
  (* The procedures of the closures raise what their callback clauses declare. *)
  let raising =
    raising
    @ List.concat_map polymorphic_functions ~f:(fun (worker : Polymorphic_functions.t) ->
        List.filter_map worker.callbacks ~f:(fun callback ->
            Option.map (callback_raising callback) ~f:(fun set ->
                (Polymorphic_functions.callback_procedure worker callback, set))))
  in
  (* A function of a functor body its applications share, whose exceptions are given by
     the worker's module [App]. *)
  let shared_exceptions_of f =
    let rec worker = function
      | Module_context.Worker group -> Some group
      | Function_worker (_, parent) | Proof_worker (_, parent) -> worker parent
      | Flat -> None
    in
    Option.bind
      (worker (body_destination f))
      ~f:(fun (group : Generic_modules.t) ->
        match Exceptions.shared decls.types group with
        | [] -> None
        | shared -> Some (group.name ^ ".App", List.map shared ~f:fst))
  in
  let atomic_procedures =
    List.concat_map translated ~f:(fun (name, f, _) ->
        if Option.exists f.contract ~f:(fun c -> c.atomic) then
          let implementation = body_proc_name f in
          [ (name, implementation); (implementation, implementation) ]
        else [])
    |> for_applications ~rename:(fun ~key:_ implementation -> implementation)
  in
  let witness_raising =
    for_applications ~rename:(fun ~key (position, sets) ->
        (position, List.map sets ~f:(fun (c, set) -> (c, rename_set ~key set))))
    @@ by_own_names
         (List.filter_map translated ~f:(fun (name, f, _) ->
              Option.bind (witness_parameter f) ~f:(fun (position, _, _) ->
                  Option.map (List.Assoc.find by_constructor name ~equal:String.equal)
                    ~f:(fun sets -> (name, (position, sets))))))
  in
  let procedure_context (f : Procedures.func) =
    let* environment = body_environment f in
    let f = { f with environment } in
    let data, predicates, functions, _, spec_funcs, proof_support = body_context f in
    let* generic_predicates =
      resource_generics ~types:data ~inputs:proof_support.predicate_inputs
        ~workers:generic_predicates
        (checked_predicates predicates)
    in
    let declaration_name =
      Module_context.local_name (body_destination f) (body_proc_name f)
    in
    let primitive_namespace = body_primitive_namespace f in
    let procedure_signatures =
      Option.value_map
        (List.Assoc.find procedure_signatures (proc_name f) ~equal:String.equal)
        ~default:procedure_signatures
        ~f:(fun signature ->
          List.Assoc.add procedure_signatures ~equal:String.equal (body_proc_name f)
            signature)
    in
    let procedure_signatures =
      List.fold functions.Path_bindings.entries ~init:procedure_signatures
        ~f:(fun signatures (path, target) ->
          match
            List.find checked_operations ~f:(fun operation ->
                List.mem operation.operation_paths path ~equal:Path.same)
          with
          | None -> signatures
          | Some operation -> (
              match
                List.Assoc.find signatures operation.operation_name ~equal:String.equal
              with
              | None -> signatures
              | Some signature ->
                  List.Assoc.add signatures target signature ~equal:String.equal))
    in
    let given =
      {
        (declaration_inputs data ~shared:(body_shared f) ~env:f.environment
           ~preds:predicates ~spec_funcs ~proof_support ~primitive_namespace
           ~polymorphic_functions:(body_polymorphic_registry f) ~generic_predicates
           ?current_polymorphic:
             (Program_declarations.enclosing_worker polymorphic_functions f)
           ())
        with
        functions;
        mutex_execution;
        visibility_execution;
        raw_flow =
          List.exists procedure_signatures ~f:(fun (_, signature) ->
              Raw_contract.any signature.procedure_raw)
          || List.exists
               (scopes.source.field_disciplines
              @ scopes.source.signature_field_disciplines) ~f:(fun field ->
                 field.Field_disciplines.raw);
        lifted;
        pasts;
        past_returns;
        ghost_args;
        domain_calls =
          Option.value
            (List.Assoc.find domain_plans (proc_name f) ~equal:String.equal)
            ~default:[];
        procedure_signatures;
        raising;
        witness_raising;
        atomic_procedures;
        libraries = library_calls libraries;
        contracted_values;
        local_calls;
        shared_exceptions = shared_exceptions_of f;
        instances =
          List.map scopes.source.proof_applications
            ~f:(fun (application : Functor_context.application) ->
              (application.result, application.bindings));
        universal_result = Option.map f.universal ~f:(fun u -> u.result);
        specialized_calls;
        annotations;
        proof_lemmas =
          (let context = body_module_context f in
           module_lemmas context
             ~project:(Module_context.project_type context)
             (lemma_context ~at:f.loc (Some context.scope)));
        predicate_bodies =
          (let context = body_module_context f in
           List.map (body_contexts ~at:f.loc (Some context.scope)) ~f:(fun (key, body) ->
               ( key,
                 {
                   body with
                   project_type =
                     (fun typ ->
                       Module_context.project_type context (body.project_type typ));
                 } )));
        access_proofs;
        return_proofs;
        initializations;
        linearizations;
      }
    in
    Ok (f, given, declaration_name)
  in
  let* procedure_contexts =
    all
      (List.filter funcs ~f:(fun f ->
           match body_owner f with Some (_, false) -> false | _ -> true))
      ~f:procedure_context
  in
  let* procs, state =
    State.run_from state
    @@
    let open State.Syntax in
    let* signatures =
      State.all procedure_contexts ~f:(fun (f, given, _) ->
          (* Earlier calls name their implicit arguments: [with { x = t }]. *)
          if
            not
              (Option.exists f.contract ~f:(fun contract -> contract.atomic)
              || Closure_specs.is_apply (Ident.name f.id))
          then State.return None
          else
            let+ parameters =
              procedure_implicit_names ~given
                ~past_structures:(past_structures ~symbolic:true f)
                ~proc_name:(body_proc_name f) f
            in
            Some (body_proc_name f, parameters))
    in
    let* () =
      State.modify (fun (state : State.state) ->
          {
            state with
            tables =
              {
                state.tables with
                procedure_implicits =
                  List.filter_opt signatures @ state.tables.procedure_implicits;
              };
          })
    in
    State.all procedure_contexts ~f:(fun (f, given, declaration_name) ->
        let+ member =
          proc ~given
            ~past_structures:(past_structures ~symbolic:true f)
            ~proc_name:(body_proc_name f) ~pure:(is_pure f) ~declaration_name
            ~pure_name:(body_pure_reference f) f
        in
        Some (f, member))
  in
  let* callback_interfaces, state =
    State.run_from state
    @@
    let open State.Syntax in
    State.all procedure_contexts ~f:(fun (f, given, _) ->
        match given.current_polymorphic with
        | Some worker
          when (not (List.is_empty worker.callbacks))
               && Ident.same worker.Polymorphic_functions.id f.id ->
            let* given = State.of_result (with_given_predicates given f) in
            let+ interfaces = callback_interface ~given ~contract:f.contract worker in
            Some interfaces
        | _ -> State.return None)
  in
  let callback_interfaces =
    List.concat (List.filter_opt callback_interfaces) @ library_callback_interfaces
  in
  let* closures, state =
    let requests = state.State.tables.closure_requests in
    State.run_from state
    @@
    let open State.Syntax in
    State.all requests ~f:(fun (request : closure_request) ->
        let* f, given =
          State.of_result
            (Report.expect ~at:request.closure_loc "The context of a closure's call"
               (List.find_map procedure_contexts ~f:(fun (f, given, _) ->
                    Option.some_if
                      (String.equal (body_proc_name f) request.closure_caller)
                      (f, given))))
        in
        (* The caller's own given predicates, which choices may name. *)
        let* given = State.of_result (with_given_predicates given f) in
        let+ member, dependencies = closure_module ~given request in
        {
          closure_module_namespace = request.closure_namespace;
          closure_module_name = request.closure_name;
          closure_member = member;
          closure_dependencies = dependencies;
        })
  in
  let state = { state with State.tables = { state.State.tables with closures } } in
  let* task_members, state =
    State.run_from state
    @@ let open State.Syntax in
       State.all
         (List.filter decls.tasks ~f:(fun task -> task.Task_facades.emit))
         ~f:(fun task ->
           let* operation, given, _ =
             State.of_result (procedure_context task.Task_facades.operation)
           in
           let given =
             {
               given with
               types =
                 Generic_parameters.types ~environment:operation.body.exp_env task.worker
                   given.types;
               primitive_namespace = String.split task.worker.name ~on:'.';
               current_polymorphic = None;
             }
           in
           let+ members, dependencies =
             Task_facades.member ~given
               ~past_structures:(past_structures ~symbolic:true task.operation)
               ~proc_name:(body_proc_name operation) { task with operation }
           in
           (task.worker.name, members, dependencies))
  in
  let pure_funcs = List.filter_opt pure_funcs and procs = List.filter_opt procs in
  Ok
    ( {
        library_modules;
        library_worker_members;
        publication_members;
        generic_interfaces;
        checked_module_members;
        type_constructor_factories;
        action_check_lists;
        pending_member_lists;
        pred_members;
        lemma_members;
        logical_members;
        pure_funcs;
        procs;
        task_members;
        callback_interfaces;
      },
      state )
