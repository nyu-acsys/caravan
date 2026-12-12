(** The items of a program: data types, functions, local functions, shared structures and
    their members, and forwarding for checked views. *)

open Base
open Translate_context
open Spec_terms
open Proof_terms
open Atomic_proofs
open Procedures

let binding_name_location (binding : Typedtree.value_binding) =
  match binding.vb_pat.pat_desc with
  | Tpat_var (_, name, _) -> name.loc
  | _ -> binding.vb_pat.pat_loc

(** The data types and functions of [structure], in order, with the contracts of the
    functions in [annotations], or in [interface], by their names. *)
let items ?(closures = Closure_values.empty) ?(libraries = []) (source : Source.t)
    (inventory : Module_inventory.t) =
  (* Signatures with whether their own values take their predicates here: an interface
     without an owner gives them only to its nested modules' values. *)
  let predicate_signatures =
    List.map inventory.constraints ~f:(fun constraint_ ->
        ( constraint_.Module_inventory.signature,
          Option.is_some constraint_.Module_inventory.owner ))
    @ List.map inventory.bindings ~f:(fun binding ->
        (binding.Module_inventory.expected, true))
  in
  (* The values of [signature] and of its nested modules, with the predicates those
     modules declare, which hide the enclosing signature's. *)
  let rec values_within ~own hidden (signature : Module_inventory.signature_view) =
    (if own then
       List.map signature.signature_values ~f:(fun (_, value) -> (value, hidden))
     else [])
    @ List.concat_map signature.signature_modules ~f:(fun (_, nested) ->
        let body = nested.Module_inventory.signature_body in
        values_within ~own:true (List.map body.signature_resources ~f:fst @ hidden) body)
  in
  let* signature_predicates =
    all predicate_signatures ~f:(fun (signature, own) ->
        all signature.Module_inventory.signature_resources ~f:(fun (name, resource) ->
            let environment = Source.annotation_env source resource.site.environment in
            let* parameters =
              Proof_bindings.parameter_types environment resource.declaration.pred_params
            in
            Ok
              (List.filter_map (values_within ~own [] signature)
                 ~f:(fun (value, hidden) ->
                   if List.mem hidden name ~equal:String.equal then None
                   else
                     let parameters =
                       Compiler_types.map_group parameters ~f:(fun typ ->
                           Subst.type_expr value.origin_projection
                             (Subst.type_expr resource.substitution typ))
                     in
                     Some (value.declaration.val_id, name, parameters)))))
  in
  let signature_predicates = List.concat (List.concat signature_predicates) in
  let* data =
    all inventory.types ~f:(fun (entry : Module_inventory.type_definition) ->
        let* data = Datatypes.of_declaration entry.declaration in
        let data =
          {
            data with
            closure =
              List.find_map closures.types ~f:(fun closure ->
                  Option.some_if
                    (Ident.same closure.declaration.typ_id entry.declaration.typ_id)
                    closure.function_type);
          }
        in
        let data = Datatypes.with_paths data entry.paths in
        let base = String.concat ~sep:"_" (entry.namespace @ [ data.module_name ]) in
        let data = Datatypes.with_name data (Fresh_names.fresh base) in
        let heap =
          Option.map data.heap
            ~f:
              (List.map ~f:(fun (field : Datatypes.field) ->
                   { field with raven_field = Fresh_names.fresh field.raven_field }))
        in
        Ok { data with heap })
  in
  let* library = Exceptions.library_declared source.env libraries in
  let* exceptions = Exceptions.datatype ~library inventory.structure in
  let data = data @ Option.to_list exceptions in
  let same_scope (a : Module_inventory.value) (b : Module_inventory.value) =
    let a = a.site.scope.location and b = b.site.scope.location in
    a.loc_start.pos_cnum = b.loc_start.pos_cnum && a.loc_end.pos_cnum = b.loc_end.pos_cnum
  in
  let function_type (entry : Module_inventory.value) =
    let rec arrow typ =
      match
        Types.get_desc (Ctype.expand_head entry.Module_inventory.site.environment typ)
      with
      | Tarrow _ -> true
      | Tpoly (body, []) -> arrow body
      | _ -> false
    in
    arrow entry.binding.vb_pat.pat_type
  in
  let* functions =
    List.fold_result inventory.values ~init:[]
      ~f:(fun functions (entry : Module_inventory.value) ->
        let vb = entry.binding in
        match (vb.vb_pat.pat_desc, function_parts vb.vb_expr) with
        | Tpat_var (id, _, _), Some (params, body) ->
            let* params, body = Optional_parameters.lower params body in
            let* () = Datatypes.validate_indices data ~at:vb.vb_loc vb.vb_pat.pat_type in
            let site = entry.site in
            let* own =
              contract_with_origin_after ~scope:site.scope site.annotations
                ~item_loc:site.item_loc ~next:site.next
            in
            let* supplied =
              all entry.signatures ~f:(fun (view : Module_inventory.signature_value) ->
                  let site = view.site in
                  let* contract =
                    contract_with_origin_after ~scope:site.scope site.annotations
                      ~item_loc:site.item_loc ~next:site.next
                  in
                  let* () =
                    match contract with
                    | None -> Ok ()
                    | Some (contract, _) ->
                        let* () =
                          Signature_contract.lowerable source view
                            ~environment:
                              (Source.annotation_env source ~at:entry.site.item_loc
                                 entry.site.environment)
                            contract
                        in
                        Signature_contract.check
                          ~predicates:(function
                            | S.Qid id ->
                                List.find_map signature_predicates
                                  ~f:(fun (value, name, parameters) ->
                                    Option.some_if
                                      (Ident.same value view.declaration.val_id
                                      && String.equal name id.pid_str)
                                      parameters)
                            | Qdot _ -> None)
                          ~restricted:(not (List.is_empty entry.namespace))
                          ~logical_types:source.Source.logical_types source view contract
                  in
                  Ok (Option.map contract ~f:(fun contract -> (contract, site.item_loc))))
            in
            let supplied = List.filter_opt supplied in
            let* () =
              match own with
              | None -> Ok ()
              | Some (actual, annotation) ->
                  List.fold_result entry.signatures ~init:() ~f:(fun () signature ->
                      let site = signature.Module_inventory.site in
                      let* expected =
                        Annotation.contract_after ~scope:site.scope
                          ~item_loc:site.item_loc ~next:site.next site.annotations
                      in
                      Callable_contract.check ~at:site.item_loc
                        ~related:[ (annotation.loc, "The implementation contract") ]
                        ~expected:(Option.map expected ~f:fst) ~actual:(Some actual) ())
            in
            let* contract =
              match (own, supplied) with
              | Some _, (_, at) :: _ ->
                  let root = List.is_empty entry.namespace in
                  error vb.vb_loc
                    ~related:
                      [
                        ( at,
                          if root then "Its contract in the interface"
                          else "Its contract in the signature" );
                      ]
                    (if root then
                       Printf.sprintf
                         "%s has a contract in its interface and another one here"
                         (Ident.name id)
                     else
                       "A function has a contract in its signature and another one here")
              | None, (contract, _) :: [] -> Ok (Some contract)
              | None, [] -> Ok None
              | Some _, []
                when (not (List.is_empty entry.signatures))
                     && not (List.is_empty entry.namespace) ->
                  error vb.vb_loc
                    "An exported module member's contract must be declared in its \
                     signature"
              | Some contract, [] -> Ok (Some contract)
              | None, _ :: (_, at) :: _ ->
                  error at "Multiple contracts for a module member are unsupported"
            in
            let contract_origin = Option.map contract ~f:snd in
            let contract =
              Option.map contract ~f:(fun (contract, _) ->
                  Callback_lifting.with_agreements
                    ~argument_types:(Callback_lifting.parameter_types params)
                    contract)
            in
            let earlier =
              List.take_while inventory.values ~f:(fun other ->
                  not (phys_equal other entry))
            in
            let later = List.drop inventory.values (List.length earlier + 1) in
            let same_name other =
              same_scope entry other
              &&
              match other.Module_inventory.binding.vb_pat.pat_desc with
              | Tpat_var (other, _, _) -> String.equal (Ident.name id) (Ident.name other)
              | _ -> false
            in
            let base =
              if List.is_empty entry.namespace && List.exists later ~f:same_name then
                Printf.sprintf "%s_%d" (Ident.name id)
                  (1 + List.count earlier ~f:same_name)
              else
                String.uncapitalize
                  (String.concat ~sep:"_" (entry.namespace @ [ Ident.name id ]))
            in
            let base = String.map base ~f:(function '.' -> '_' | c -> c) in
            Ok
              ({
                 id;
                 namespace = entry.namespace;
                 paths = entry.paths;
                 environment =
                   Source.annotation_env source ~at:site.item_loc site.environment;
                 signature_sites = entry.signatures;
                 scheme_type = vb.vb_pat.pat_type;
                 source_scheme = None;
                 lexical_owner = None;
                 raven_name = Fresh_names.fresh base;
                 params;
                 body;
                 loc = vb.vb_loc;
                 name_loc = binding_name_location vb;
                 contract;
                 contract_origin;
                 next =
                   (let next =
                      Option.value site.next
                        ~default:
                          {
                            site.scope.location with
                            loc_start = site.scope.location.loc_end;
                          }
                    in
                    (* A lifted spawned lambda's body lies in a later item: its return
                       annotations are those at the body's end. *)
                    let body_end = body.exp_loc.loc_end in
                    if next.loc_start.pos_cnum < body_end.pos_cnum then
                      Some { next with loc_start = body_end; loc_end = body_end }
                    else Some next);
                 prefix = [];
                 prefix_count = 0;
                 captured = [];
                 role = None;
                 universal = None;
                 manual =
                   manual_after ~scope:site.scope site.annotations ~item_loc:site.item_loc
                     ~next:site.next;
                 trusted =
                   Library_functors.is_stub vb
                   || trusted_after ~scope:site.scope site.annotations
                        ~item_loc:site.item_loc ~next:site.next;
                 stub = Library_functors.is_stub vb;
               }
              :: functions)
        | Tpat_var _, None when function_type entry ->
            begin match vb.vb_expr.exp_desc with
            | Texp_ident (path, _, _) ->
                let* contracts =
                  let site = entry.site in
                  let* own =
                    contract_after ~scope:site.scope site.annotations
                      ~item_loc:site.item_loc ~next:site.next
                  in
                  let* supplied =
                    all entry.signatures
                      ~f:(fun (view : Module_inventory.signature_value) ->
                        let site = view.site in
                        contract_after ~scope:site.scope site.annotations
                          ~item_loc:site.item_loc ~next:site.next)
                  in
                  Ok (own :: supplied)
                in
                let* () =
                  if List.exists contracts ~f:Option.is_some then
                    unsupported vb.vb_loc "Contracts on function value aliases"
                  else Ok ()
                in
                let* path =
                  Source.normalize_value_path entry.site.environment
                    ~at:vb.vb_expr.exp_loc path
                in
                begin match
                  List.find functions ~f:(fun target ->
                      List.mem target.paths path ~equal:Path.same)
                with
                | None ->
                    unsupported vb.vb_loc
                      "A function value alias that does not refer to an earlier \
                       translated function"
                | Some target ->
                    let* () =
                      List.fold_result
                        (List.zip_exn entry.signatures (List.tl_exn contracts))
                        ~init:()
                        ~f:(fun
                            ()
                            ((signature : Module_inventory.signature_value), expected)
                          ->
                          Callable_contract.check ~at:signature.site.item_loc
                            ~related:[ (target.loc, "The aliased operation") ]
                            ~expected ~actual:target.contract ())
                    in
                    let paths =
                      List.fold entry.paths ~init:target.paths ~f:(fun paths path ->
                          if List.mem paths path ~equal:Path.same then paths
                          else paths @ [ path ])
                    in
                    Ok
                      (List.map functions ~f:(fun function_ ->
                           if phys_equal function_ target then { function_ with paths }
                           else function_))
                end
            | _ -> unsupported vb.vb_loc "This definition"
            end
        | _ -> unsupported vb.vb_loc "This definition")
  in
  Ok (data, List.rev functions)

(** The identifiers that [e] refers to by a name of its own. *)
let referenced (e : Typedtree.expression) : Ident.t list =
  let found = ref [] in
  let expr iterator (e : Typedtree.expression) =
    begin match e.exp_desc with
    | Texp_ident (Pident id, _, _) -> found := id :: !found
    | _ -> ()
    end;
    Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with expr } in
  iterator.expr iterator e;
  !found

(** An iterator collecting the identifiers that patterns bind, and what it found. *)
let binders () =
  let found = ref [] in
  let pat : type k. Tast_iterator.iterator -> k Typedtree.general_pattern -> unit =
   fun iterator p ->
    begin match p.pat_desc with
    | Tpat_var (id, _, _) | Tpat_alias (_, id, _, _, _) ->
        found := (id, p.pat_type, p.pat_loc) :: !found
    | _ -> ()
    end;
    Tast_iterator.default_iterator.pat iterator p
  in
  ({ Tast_iterator.default_iterator with pat }, found)

(** The identifiers that the patterns of [e] bind, with their types and locations. *)
let typed_bound_in (e : Typedtree.expression) =
  let iterator, found = binders () in
  iterator.expr iterator e;
  !found

(** The identifiers that the patterns of [e] bind, its functions' parameters included. *)
let bound_in (e : Typedtree.expression) : Ident.t list =
  List.map (typed_bound_in e) ~f:(fun (id, _, _) -> id)

(** The identifiers that the parameters [params] bind, in order. *)
let params_bound (params : Typedtree.function_param list) : Ident.t list =
  let iterator, found = binders () in
  List.iter params ~f:(fun p ->
      match p.fp_kind with
      | Tparam_pat pat -> iterator.pat iterator pat
      | Tparam_optional_default (pat, _) -> iterator.pat iterator pat);
  List.rev_map !found ~f:(fun (id, _, _) -> id)

(** The variables of [outer]'s context that [body] uses, other than [own] and [excluded],
    and their parameters, which a function lifted from it takes. *)
let captured_parameters ?(also = []) ~(outer : func) ~outer_bound ~own ~excluded ~at
    (body : Typedtree.expression) =
  let captured =
    List.filter
      (referenced body @ also)
      ~f:(fun x ->
        List.mem outer_bound x ~equal:Ident.same
        && (not (List.mem own x ~equal:Ident.same))
        && not (List.mem excluded x ~equal:Ident.same))
    |> List.dedup_and_sort ~compare:Ident.compare
  in
  let typed =
    let iterator, found = binders () in
    List.iter outer.params ~f:(fun p ->
        match p.fp_kind with
        | Tparam_pat pat -> iterator.pat iterator pat
        | Tparam_optional_default (pat, _) -> iterator.pat iterator pat);
    !found @ typed_bound_in outer.body
  in
  let* parameters =
    all captured ~f:(fun x ->
        match List.find typed ~f:(fun (y, _, _) -> Ident.same x y) with
        | Some (_, t, at) ->
            let uid = Shape.Uid.internal_not_actually_unique in
            let pattern : Typedtree.pattern =
              {
                pat_desc = Tpat_var (x, Location.mkloc (Ident.name x) at, uid);
                pat_loc = at;
                pat_extra = [];
                pat_type = t;
                pat_env = body.exp_env;
                pat_attributes = [];
              }
            in
            Ok
              {
                Typedtree.fp_arg_label = Nolabel;
                fp_param = x;
                fp_partial = Total;
                fp_kind = Tparam_pat pattern;
                fp_newtypes = [];
                fp_loc = at;
              }
        | None ->
            error at
              (Printf.sprintf "The type of %s, which this local function uses, is unknown"
                 (Ident.name x)))
  in
  Ok (captured, parameters)

(** The declarations of the ghost names of [outer] that its callback clauses for the
    callbacks among [captured] use, which a lifted lambda calling them takes as its first
    implicit parameters. *)
let outer_callback_names (outer : func) captured =
  let captured = List.map captured ~f:Ident.name in
  let clauses =
    List.filter
      (Option.value_map outer.contract ~default:[] ~f:(fun c -> c.S.callbacks))
      ~f:(fun clause ->
        Option.exists clause.S.callback_contract.header ~f:(fun h ->
            List.mem captured h.S.hd_name.pid_str ~equal:String.equal))
  in
  let parameters = Callback_lifting.named_parameters outer.params in
  let* declarations =
    all clauses ~f:(fun clause ->
        let* names, lifted =
          Callback_lifting.outer_names ~contract:outer.contract ~parameters
            clause.S.callback_contract
        in
        let declared =
          Option.value_map lifted.header ~default:[] ~f:(fun h ->
              List.take h.S.hd_implicit (List.length names))
        in
        Ok
          (List.filter declared ~f:(fun p ->
               not
                 (List.mem p.S.implicit_name.pid_attrs Callback_lifting.value_attribute
                    ~equal:String.equal))))
  in
  Ok
    (List.concat declarations
    |> List.stable_dedup ~compare:(fun (p : S.implicit_param) q ->
        String.compare p.implicit_name.pid_str q.implicit_name.pid_str))

type callee = {
  callee_paths : Path.t list;
  callee_contract : S.contract option;
  callee_parameter_names : string option list;  (** By position. *)
  callee_parameters : (string * Types.type_expr * Location.t) list;
      (** The named parameters, with their types and locations. *)
  callee_scheme : Types.type_expr;
  callee_variables : (string * Types.type_expr) list;
      (** The type variables that its contract names where its type does not. *)
}
(** A function that calls may pass lambdas to: one of the program, or of a library. *)

let callee_of_func ~types (f : func) =
  let* callee_variables = Procedures.own_contract_type_variables ~types f in
  Ok
    {
      callee_paths = f.paths;
      callee_contract = f.contract;
      callee_parameter_names =
        List.map f.params ~f:(fun p ->
            match p.Typedtree.fp_kind with
            | Tparam_pat { pat_desc = Tpat_var (x, _, _); _ } -> Some (Ident.name x)
            | _ -> None);
      callee_parameters = Callback_lifting.named_parameters f.params;
      callee_scheme = f.scheme_type;
      callee_variables;
    }

(** The function [path] of type [scheme] with [contract], as a callee whose parameters its
    contract's header names. *)
let header_callee ~path ~scheme (contract : S.contract) =
  let rec arguments (typ : Types.type_expr) =
    match Types.get_desc typ with
    | Tarrow (_, argument, result, _) -> argument :: arguments result
    | Tpoly (typ, []) -> arguments typ
    | _ -> []
  in
  let names =
    Option.value_map contract.header ~default:[] ~f:(fun h ->
        List.filter_map h.S.hd_args ~f:(function
          | S.Lvar id -> Some (Some id)
          | Lwild | Lunit _ -> Some None
          | Lghost _ -> None))
  in
  let arguments = arguments scheme in
  {
    callee_paths = [ path ];
    callee_contract = Some contract;
    callee_parameter_names =
      List.map names ~f:(Option.map ~f:(fun (id : S.id) -> id.pid_str));
    callee_parameters =
      List.filter_map
        (List.zip_exn
           (List.take names (List.length arguments))
           (List.take arguments (List.length names)))
        ~f:(fun (name, typ) ->
          Option.map name ~f:(fun (id : S.id) -> (id.pid_str, typ, id.pid_loc)));
    callee_scheme = scheme;
    callee_variables = [];
  }

(** A contract of [lib]'s value of type [scheme] declared in [environment] with its types,
    and unless not [names] the library's own predicates, qualified, as callers read it. *)
let for_callers ?(names = true) (source : Source.t) (lib : Library_modules.t) ~environment
    ~scheme ~at =
  let environment = Source.annotation_env source environment in
  let variables = Signature_contract.named_variables scheme in
  let pty (t : S.pty) =
    match Source.ocaml_type ~variables ~closed:false environment ~at t with
    | Ok typ -> Callback_lifting.pty_of_type ~at (Subst.type_expr lib.projection typ)
    | Error _ -> t
  in
  let qualid : S.qualid -> S.qualid option = function
    | Qid x
      when names
           && List.Assoc.mem lib.signature.signature_resources x.pid_str
                ~equal:String.equal ->
        Some (Qdot (Qid (S.mk_id ~loc:x.pid_loc lib.library_name), x))
    | _ -> None
  in
  Callback_lifting.map_contract_types ~pty ~qualid

(** The functions of [libraries] whose contracts have callback clauses, as callees: their
    parameters are named by their contracts' headers. *)
let library_callees (source : Source.t) (libraries : Library_modules.t list) =
  let* callees =
    all libraries ~f:(fun lib ->
        let* contracts = library_contracts lib in
        Ok
          (List.filter_map contracts ~f:(fun (name, (contract, _)) ->
               if List.is_empty contract.S.callbacks then None
               else
                 let path = Path.Pdot (lib.library_path, name) in
                 let declaration = Env.find_value path source.env in
                 let value =
                   List.Assoc.find_exn lib.signature.signature_values name
                     ~equal:String.equal
                 in
                 (* Lifted lambdas read its given predicates and callback clauses. *)
                 let read =
                   for_callers source lib ~environment:value.site.environment
                     ~scheme:declaration.val_type ~at:value.declaration.val_loc
                     {
                       S.empty_contract with
                       given = contract.S.given;
                       callbacks = contract.callbacks;
                     }
                 in
                 let contract =
                   { contract with given = read.given; callbacks = read.callbacks }
                 in
                 Some (header_callee ~path ~scheme:declaration.val_type contract))))
  in
  Ok (List.concat callees)

(** The names of the parameters [params], for those that are variables. *)
let variable_names (params : Typedtree.function_param list) =
  List.map params ~f:(fun p ->
      match p.Typedtree.fp_kind with
      | Tparam_pat { pat_desc = Tpat_var (x, _, _); _ } -> Some (Ident.name x)
      | Tparam_pat _ | Tparam_optional_default _ -> None)

(** The parameters among [params] whose callback [clauses] have nested callback clauses,
    as callees in the body they bind. *)
let parameter_callees (params : Typedtree.function_param list) (clauses : S.callback list)
    =
  List.filter_map params ~f:(fun p ->
      match p.Typedtree.fp_kind with
      | Tparam_pat { pat_desc = Tpat_var (id, _, _); pat_type; _ } ->
          List.find_map clauses ~f:(fun clause ->
              let contract = clause.S.callback_contract in
              Option.bind contract.header ~f:(fun h ->
                  Option.some_if
                    (String.equal h.S.hd_name.pid_str (Ident.name id)
                    && not (List.is_empty contract.callbacks))
                    (header_callee ~path:(Path.Pident id) ~scheme:pat_type contract)))
      | _ -> None)

(** The callback parameters of [f] with nested callback clauses, as callees in its body.
*)
let nested_callees (f : func) =
  let parameters = Callback_lifting.named_parameters f.params in
  (* With the values of [f] that their nested clauses name, which [f] passes. *)
  let passing (clause : S.callback) =
    match
      Callback_lifting.outer_names ~contract:f.contract ~parameters
        clause.callback_contract
    with
    | Ok (_, callback_contract) -> { clause with callback_contract }
    | Error _ -> clause
  in
  parameter_callees f.params
    (Option.value_map f.contract ~default:[] ~f:(fun c ->
         List.map c.S.callbacks ~f:passing))

(** The parameters of [lambda], passed for [callee]'s callback [clause], with nested
    callback clauses, as callees in its body: with the values of [callee] that they name,
    which [lambda] passes on. *)
let lambda_callees (lambda : Typedtree.expression) (callee : callee) (clause : S.callback)
    =
  match function_parts lambda with
  | None -> []
  | Some (params, _) ->
      let contract =
        match
          Callback_lifting.outer_names ~contract:callee.callee_contract
            ~parameters:callee.callee_parameters clause.callback_contract
        with
        | Ok (_, contract) -> contract
        | Error _ -> clause.callback_contract
      in
      let passing (nested : S.callback) =
        match
          Callback_lifting.outer_names ~contract:(Some contract) ~parameters:[]
            nested.callback_contract
        with
        | Ok (_, callback_contract) -> { nested with callback_contract }
        | Error _ -> nested
      in
      parameter_callees params
        (List.map contract.callbacks ~f:(fun nested ->
             Callback_lifting.headed_by ~clause:contract ~own:(variable_names params)
               (passing nested)))

(** The lambdas that the application [e] of [path] passes for callback parameters of a
    function among [callees], with the callee's callback clause for each. *)
let callback_lambdas ~(callees : callee list) (e : Typedtree.expression) path callee_type
    arguments =
  let path =
    Result.ok (Source.normalize_value_path e.exp_env ~at:e.exp_loc path)
    |> Option.value ~default:path
  in
  match
    List.find callees ~f:(fun callee ->
        List.mem callee.callee_paths path ~equal:Path.same)
  with
  | None -> []
  | Some callee ->
      let clauses =
        Option.value_map callee.callee_contract ~default:[] ~f:(fun c -> c.S.callbacks)
      in
      let parameter_names = callee.callee_parameter_names in
      let expressions =
        List.filter_map arguments ~f:(function
          | _, Typedtree.Arg argument -> Some argument
          | _, Omitted () -> None)
      in
      List.filter_mapi arguments ~f:(fun i (_, argument) ->
          match (argument, List.nth parameter_names i) with
          | ( Typedtree.Arg ({ Typedtree.exp_desc = Texp_function _; _ } as lambda),
              Some (Some name) ) ->
              List.find_map clauses ~f:(fun (clause : S.callback) ->
                  Option.bind clause.callback_contract.header ~f:(fun h ->
                      Option.some_if
                        (String.equal h.S.hd_name.pid_str name)
                        ( e,
                          callee_type,
                          lambda,
                          Callback_lifting.lambda_extent ~call:e.exp_loc expressions
                            lambda,
                          callee,
                          clause )))
          | _ -> None)

(** The lambda [lambda] passed at the application [e] for [callee]'s callback [clause],
    lifted to the top level with the contract that the call's choices give the clause. *)
let lift_lambda ~source ~(outer : func) ~outer_bound annotations
    ( (e : Typedtree.expression),
      callee_type,
      (lambda : Typedtree.expression),
      (extent : Location.t),
      (callee : callee),
      (clause : S.callback) ) =
  let* params, body =
    match function_parts lambda with
    | Some parts -> Ok parts
    | None -> error lambda.exp_loc "A callback other than a function"
  in
  let* params, body = Optional_parameters.lower params body in
  (* A member of a functor application has its contract's types at the application. *)
  let callee, clause =
    let head = match e.exp_desc with Texp_apply (head, _) -> head | _ -> e in
    match head.exp_desc with
    | Texp_ident (Pdot (instance, _), _, _) -> (
        match
          List.find source.Source.proof_applications ~f:(fun application ->
              Path.same application.Functor_context.result instance)
        with
        | Some { bindings; _ } ->
            ( {
                callee with
                callee_contract =
                  Option.map callee.callee_contract
                    ~f:(Callback_lifting.instance_contract bindings);
              },
              {
                clause with
                S.callback_contract =
                  Callback_lifting.instance_contract bindings clause.S.callback_contract;
              } )
        | None -> (callee, clause))
    | _ -> (callee, clause)
  in
  (* Type variables only the callee's contract names have the types the choices give. *)
  let* written = Callback_lifting.written_choices annotations ~at:e.exp_loc in
  let callee, clause =
    match
      Callback_lifting.choice_type_bindings
        (Option.value_map callee.callee_contract ~default:[] ~f:(fun c -> c.S.given))
        (Option.value_map written ~default:[] ~f:(fun c -> c.S.choices))
    with
    | [] -> (callee, clause)
    | bindings ->
        let instance =
          Callback_lifting.map_contract_types
            ~pty:(Callback_lifting.substitute_type bindings)
        in
        ( { callee with callee_contract = Option.map callee.callee_contract ~f:instance },
          { clause with S.callback_contract = instance clause.S.callback_contract } )
  in
  let* choices =
    let arguments =
      match e.exp_desc with
      | Texp_apply (_, args) ->
          Callback_lifting.argument_variables ~names:callee.callee_parameter_names
            (List.filter_map args ~f:(function
              | _, Typedtree.Arg a -> Some a
              | _, Omitted () -> None))
      | _ -> []
    in
    Callback_lifting.choices_with_defaults ~arguments annotations ~at:e.exp_loc
      ~given:(Option.value_map callee.callee_contract ~default:[] ~f:(fun c -> c.S.given))
  in
  let* () =
    match
      List.find
        (Option.value_map callee.callee_contract ~default:[] ~f:(fun c -> c.S.given))
        ~f:(fun g ->
          not
            (List.exists choices.choices ~f:(fun c ->
                 String.equal c.S.choice_name.pid_str g.S.given_name.pid_str)))
    with
    | None -> Ok ()
    | Some g ->
        let key = g.given_name.pid_str in
        error e.exp_loc
          (Printf.sprintf "This call needs a choice of %s, as given %s ... = t" key key)
  in
  (* The choices' applications of [outer]'s own given predicates take its environments, as
     at the closure's creation. *)
  let choices =
    match outer.contract with
    | Some ({ S.given = _ :: _; _ } as contract) ->
        let pass =
          S.map_term
            (S.environments_passed
               ~given:(List.map contract.given ~f:(fun g -> g.S.given_name.pid_str))
               ~parameters:(S.callback_parameters contract))
        in
        {
          choices with
          choices =
            List.map choices.choices ~f:(fun c ->
                { c with S.choice_body = pass c.S.choice_body });
        }
    | Some _ | None -> choices
  in
  (* The caller's variables that only the choices or the proof steps in the lambda name
     are captured too, unless the carried value's pattern binds them. *)
  let carried = Option.value_map choices.choices_carried ~default:[] ~f:S.pat_names in
  let* steps = Callback_lifting.lambda_proof_names annotations ~at:extent in
  let named =
    List.concat_map choices.choices ~f:(fun choice ->
        let parameters =
          carried @ List.concat_map choice.S.choice_params ~f:S.pat_names
        in
        term_names choice.choice_body
        |> List.filter ~f:(fun x -> not (List.mem parameters x ~equal:String.equal)))
    @ steps
  in
  (* A name is the caller's variable that it resolves to at the lambda, unless the lambda
     binds it itself. *)
  let own_names = List.map (params_bound params @ bound_in body) ~f:Ident.name in
  let in_scope x =
    match Env.find_value_by_name (Lident (Ident.name x)) lambda.exp_env with
    | Path.Pident y, _ -> Ident.same x y
    | _ -> false
    | exception Stdlib.Not_found -> false
  in
  let also =
    List.filter outer_bound ~f:(fun x ->
        List.mem named (Ident.name x) ~equal:String.equal
        && (not (List.mem own_names (Ident.name x) ~equal:String.equal))
        && in_scope x)
  in
  let* captured, captured_params =
    captured_parameters ~also ~outer ~outer_bound ~at:lambda.exp_loc
      ~own:(params_bound params @ bound_in body)
      ~excluded:[] body
  in
  let id = Ident.create_local (Ident.name outer.id ^ "$callback") in
  let name = outer.raven_name ^ "$callback" in
  (* The arguments that given predicates take first: the environments, the carried value. *)
  let parameters =
    Option.value_map callee.callee_contract ~default:[] ~f:(fun c ->
        List.map (S.callback_parameters c) ~f:(fun p -> p.S.pid_str))
    @ [ S.carried_name; S.execution_name ]
  in
  (* The callee's type variables, as this call instantiates them. *)
  let bindings =
    let arguments =
      Polymorphic_functions.instance_arguments ~declaration:callee.callee_scheme
        ~occurrence:callee_type
    in
    (* An unnamed variable is named as [Callback_lifting.pty_of_type] names it. *)
    let named =
      List.map arguments ~f:(fun (variable, typ) ->
          (Polymorphic_functions.variable_name variable, typ))
    in
    let contract_named =
      List.filter_map callee.callee_variables ~f:(fun (name, variable) ->
          Option.map (List.Assoc.find arguments variable ~equal:Types.eq_type)
            ~f:(fun typ -> (name, typ)))
    in
    List.map (named @ contract_named) ~f:(fun (name, typ) ->
        (name, Callback_lifting.pty_of_type ~at:e.exp_loc typ))
  in
  let* _, clause_contract =
    Callback_lifting.outer_names ~contract:callee.callee_contract
      ~parameters:callee.callee_parameters clause.callback_contract
  in
  (* A tied value that the lambda captures is the captured variable, which its own
     callbacks' clauses that name it take as a tied value too. *)
  let clause_contract =
    let header =
      Option.value_map clause_contract.header ~default:[] ~f:(fun h -> h.S.hd_implicit)
    in
    let captured_tied =
      List.filter header ~f:(fun p ->
          List.mem
            (List.map (Callback_lifting.tied_implicits clause_contract) ~f:fst)
            p.S.implicit_name.pid_str ~equal:String.equal
          && List.exists captured ~f:(fun id ->
              String.equal (Ident.name id) p.S.implicit_name.pid_str))
    in
    let is_captured_tied (p : S.implicit_param) =
      List.exists captured_tied ~f:(fun q ->
          String.equal p.implicit_name.pid_str q.S.implicit_name.pid_str)
    in
    let declare (contract : S.contract) =
      {
        contract with
        S.callbacks =
          List.map contract.callbacks ~f:(fun (c : S.callback) ->
              let inner = c.callback_contract in
              let declared =
                Option.value_map inner.header ~default:[] ~f:(fun h -> h.S.hd_implicit)
              in
              let added =
                List.filter captured_tied ~f:(fun p ->
                    (not
                       (List.exists declared ~f:(fun q ->
                            String.equal q.S.implicit_name.pid_str
                              p.S.implicit_name.pid_str)))
                    && Callback_lifting.clause_mentions inner p.S.implicit_name.pid_str)
              in
              {
                c with
                callback_contract =
                  {
                    inner with
                    header =
                      Option.map inner.header ~f:(fun h ->
                          { h with S.hd_implicit = added @ h.S.hd_implicit });
                  };
              });
      }
    in
    let clause_contract = declare clause_contract in
    {
      clause_contract with
      header =
        Option.map clause_contract.header ~f:(fun h ->
            {
              h with
              S.hd_implicit =
                List.filter h.S.hd_implicit ~f:(fun p -> not (is_captured_tied p));
            });
    }
  in
  let* outer_implicit = outer_callback_names outer captured in
  let contract =
    Callback_lifting.lifted_contract ~name:(Ident.name id)
      ~captured:(List.map captured ~f:Ident.name)
      ~outer_implicit ~own:(variable_names params) ~parameters
      ~given:(Option.value_map callee.callee_contract ~default:[] ~f:(fun c -> c.S.given))
      ~bindings ~choices clause_contract
  in
  Ok
    {
      id;
      namespace = outer.namespace;
      paths = [ Path.Pident id; Callback_lifting.lambda_path lambda ];
      environment = Source.annotation_env source ~at:lambda.exp_loc lambda.exp_env;
      signature_sites = [];
      scheme_type = lambda.exp_type;
      source_scheme = None;
      lexical_owner = Some outer.id;
      raven_name = name;
      params = captured_params @ params;
      body;
      loc = lambda.exp_loc;
      name_loc = lambda.exp_loc;
      contract = Some contract;
      contract_origin = None;
      next = Some { extent with loc_start = extent.loc_end };
      prefix = [];
      prefix_count = 0;
      captured;
      manual = outer.manual;
      trusted = false;
      stub = false;
      role = None;
      universal = None;
    }

(** [lifted], the lambdas lifted from [outer], each owned by the innermost other one
    around it that takes callbacks, whose worker instantiates its own, unless it uses
    [outer]'s callbacks. *)
let with_enclosing_owners (outer : func) (lifted : func list) =
  let outer_callbacks =
    Option.value_map outer.contract ~default:[] ~f:(fun c ->
        List.filter_map c.S.callbacks ~f:(fun clause ->
            Option.map clause.S.callback_contract.header ~f:(fun h -> h.S.hd_name.pid_str)))
  in
  let takes_callbacks (f : func) =
    Option.exists f.contract ~f:(fun c -> not (List.is_empty c.S.callbacks))
  in
  let within (inner : Location.t) (around : Location.t) =
    around.loc_start.pos_cnum <= inner.loc_start.pos_cnum
    && inner.loc_end.pos_cnum <= around.loc_end.pos_cnum
  in
  List.map lifted ~f:(fun (f : func) ->
      let uses_outer_callbacks =
        List.exists f.captured ~f:(fun id ->
            List.mem outer_callbacks (Ident.name id) ~equal:String.equal)
      in
      let enclosing =
        List.filter lifted ~f:(fun (g : func) ->
            (not (Ident.same f.id g.id)) && takes_callbacks g && within f.loc g.loc)
        |> List.max_elt ~compare:(fun (a : func) (b : func) ->
            Int.compare a.loc.loc_start.pos_cnum b.loc.loc_start.pos_cnum)
      in
      match enclosing with
      | Some g when not uses_outer_callbacks -> { f with lexical_owner = Some g.id }
      | Some _ | None -> f)

(** The local functions of the top-level function [outer], lifted to the top level, with
    their contracts in [annotations]: one after the function's definition, before the
    expression it is local to. A function that [continues] [outer] takes [outer]'s
    parameters first and has its contract too; another may not use [outer]'s variables. *)
let local_functions ?(callees : callee list = []) ~source (outer : func)
    (annotations : Annotation.t list) =
  let callees = ref (nested_callees outer @ callees) in
  let found = ref [] in
  let lambdas = ref [] in
  let expr iterator (e : Typedtree.expression) =
    begin match e.exp_desc with
    | Texp_let (_, [ vb ], rest) ->
        begin match (vb.vb_pat.pat_desc, function_parts vb.vb_expr) with
        | Tpat_var (id, _, _), Some (params, body) ->
            found := (vb, id, params, body, rest) :: !found
        | _ -> ()
        end
    | Texp_apply ({ exp_desc = Texp_ident (path, _, _); exp_type; _ }, arguments) ->
        let passed = callback_lambdas ~callees:!callees e path exp_type arguments in
        (* A lambda's callbacks that take callbacks are callees in its body. *)
        callees :=
          List.concat_map passed ~f:(fun (_, _, lambda, _, callee, clause) ->
              lambda_callees lambda callee clause)
          @ !callees;
        lambdas := passed @ !lambdas
    | _ -> ()
    end;
    Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with expr } in
  iterator.expr iterator outer.body;
  let outer_params = params_bound outer.params in
  let outer_bound = outer_params @ bound_in outer.body in
  let* callbacks =
    all (List.rev !lambdas) ~f:(lift_lambda ~source ~outer ~outer_bound annotations)
  in
  let callbacks = with_enclosing_owners outer callbacks in
  Result.map ~f:(fun functions -> functions @ callbacks)
  @@ all (List.rev !found)
       ~f:(fun
           ( (vb : Typedtree.value_binding),
             id,
             params,
             body,
             (rest : Typedtree.expression) )
         ->
         let* params, body = Optional_parameters.lower params body in
         let* contract =
           contract_with_origin_after annotations ~item_loc:vb.vb_loc
             ~next:(Some rest.exp_loc)
         in
         let contract_origin = Option.map contract ~f:snd in
         let contract =
           Option.map contract ~f:(fun (contract, _) ->
               Callback_lifting.with_agreements
                 ~argument_types:(Callback_lifting.parameter_types params)
                 contract)
         in
         let continues = Option.bind contract ~f:(fun c -> c.continues) in
         let* () =
           match continues with
           | Some g when not (String.equal g.pid_str (Ident.name outer.id)) ->
               error g.pid_loc
                 (Printf.sprintf "A local function of %s continues %s only"
                    (Ident.name outer.id) (Ident.name outer.id))
           | _ -> Ok ()
         in
         let prefix = if Option.is_some continues then outer_params else [] in
         let* captured, captured_params =
           captured_parameters ~outer ~outer_bound ~at:vb.vb_loc
             ~own:((id :: params_bound params) @ bound_in body)
             ~excluded:prefix body
         in
         let captured_names =
           List.map captured ~f:(fun x -> S.Lvar (S.mk_id ~loc:vb.vb_loc (Ident.name x)))
         in
         (* The contract of the function continued, with its parameters first. *)
         let contract =
           match (contract, continues, outer.contract) with
           | Some c, Some _, Some oc ->
               let names (f_params : Typedtree.function_param list) (h : S.header option)
                   =
                 match h with
                 | Some h -> h.hd_args
                 | None ->
                     List.map f_params ~f:(fun p ->
                         match p.fp_kind with
                         | Tparam_pat { pat_desc = Tpat_var (x, _, _); pat_loc; _ } ->
                             S.Lvar (S.mk_id ~loc:pat_loc (Ident.name x))
                         | _ -> S.Lwild)
               in
               let header =
                 {
                   S.hd_name =
                     S.mk_id ~loc:vb.vb_loc
                       ~attrs:
                         (Option.value_map c.header ~default:[] ~f:(fun h ->
                              h.hd_name.pid_attrs))
                       (Ident.name id);
                   hd_ret =
                     Option.value_map c.header ~default:[ S.Lwild ] ~f:(fun h -> h.hd_ret);
                   hd_args =
                     names outer.params oc.header @ captured_names @ names params c.header;
                   hd_implicit =
                     Option.value_map c.header ~default:[] ~f:(fun h -> h.hd_implicit);
                   hd_arg_types = [];
                   hd_ret_type = None;
                 }
               in
               Some
                 {
                   c with
                   header = Some header;
                   atomic = oc.atomic;
                   requires = oc.requires @ c.requires;
                   atomic_requires = oc.atomic_requires;
                   atomic_ensures = oc.atomic_ensures;
                 }
           | Some c, None, _ ->
               (* Its own contract, which names the variables it uses as they are named. *)
               Some
                 (match c.header with
                 | Some h ->
                     {
                       c with
                       header = Some { h with hd_args = captured_names @ h.hd_args };
                     }
                 | None -> c)
           | _ -> contract
         in
         let prefix_params = if Option.is_some continues then outer.params else [] in
         Ok
           {
             id;
             namespace = outer.namespace;
             paths = [ Path.Pident id ];
             environment = Source.annotation_env source ~at:rest.exp_loc rest.exp_env;
             signature_sites = [];
             scheme_type = vb.vb_pat.pat_type;
             source_scheme = None;
             lexical_owner = Some outer.id;
             raven_name = outer.raven_name ^ "$local$" ^ Ident.name id;
             params = prefix_params @ captured_params @ params;
             body;
             loc = vb.vb_loc;
             name_loc = binding_name_location vb;
             contract;
             contract_origin;
             next = Some rest.exp_loc;
             prefix;
             prefix_count = List.length prefix_params;
             captured;
             manual =
               outer.manual
               || manual_after annotations ~item_loc:vb.vb_loc ~next:(Some rest.exp_loc);
             trusted =
               trusted_after annotations ~item_loc:vb.vb_loc ~next:(Some rest.exp_loc);
             stub = false;
             role = Option.map continues ~f:(fun _ -> outer.id);
             universal = None;
           })

(** Resolves annotations to one source expression each, including nested calls. *)
let attached_expressions ?(all_expressions = false) ?(innermost = false)
    (source : Source.t) typed annotations ~kind ~is_target ~description =
  let attached =
    List.filter_map annotations ~f:(fun a ->
        if Poly.equal (Annotation.kind a) kind then
          let rec anchor i =
            if i > 0 && Char.is_whitespace source.text.[i - 1] then anchor (i - 1)
            else
              match
                List.find source.comments ~f:(fun (_, at) ->
                    at.Location.loc_end.pos_cnum = i)
              with
              | Some (_, at) -> anchor at.loc_start.pos_cnum
              | None -> i
          in
          Some (anchor a.loc.loc_start.pos_cnum, a)
        else None)
  in
  let expressions = ref [] in
  let collect_expression iterator (e : Typedtree.expression) =
    let eligible = is_target e in
    if all_expressions then
      begin if eligible then expressions := (e, true) :: !expressions
      end
    else
      begin match e.exp_desc with
      | Texp_apply _ | Texp_record _ -> expressions := (e, eligible) :: !expressions
      | _ when eligible -> expressions := (e, true) :: !expressions
      | _ -> ()
      end;
    Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with expr = collect_expression } in
  iterator.structure iterator typed;
  let* attached =
    all attached ~f:(fun (anchor, annotation) ->
        let target =
          Option.bind annotation.Annotation.outline ~f:(fun outline -> outline.target)
        in
        let candidates =
          List.filter !expressions ~f:(fun (e, _) ->
              match target with
              | Some target ->
                  let matches (at : Location.t) =
                    at.loc_start.pos_cnum = target.loc_start.pos_cnum
                    && at.loc_end.pos_cnum = target.loc_end.pos_cnum
                  in
                  matches e.exp_loc
                  || List.exists e.exp_extra ~f:(fun (_, at, _) -> matches at)
              | None ->
                  (anchor = step_end e
                  &&
                  match e.exp_desc with
                  | Texp_apply (callee, _) -> anchor >= callee.exp_loc.loc_end.pos_cnum
                  | _ -> true)
                  || anchor = e.exp_loc.loc_end.pos_cnum
                  || List.exists e.exp_extra ~f:(fun (_, at, _) ->
                      anchor = at.loc_end.pos_cnum))
        in
        match
          List.min_elt candidates ~compare:(fun (a, _) (b, _) ->
              match
                Int.compare a.exp_loc.loc_start.pos_cnum b.exp_loc.loc_start.pos_cnum
              with
              | 0 -> Int.compare b.exp_loc.loc_end.pos_cnum a.exp_loc.loc_end.pos_cnum
              | order -> if innermost then -order else order)
        with
        | None | Some (_, false) -> error annotation.loc description
        | Some (expression, true) -> Ok (expression, annotation))
  in
  let span ((e : Typedtree.expression), _) =
    (e.exp_loc.loc_start.pos_cnum, e.exp_loc.loc_end.pos_cnum)
  in
  let* () =
    match
      List.find_a_dup attached ~compare:(fun a b -> Poly.compare (span a) (span b))
    with
    | None -> Ok ()
    | Some (_, annotation) ->
        error annotation.loc "This expression has more than one annotation of this kind"
  in
  Ok attached

(** Resolves annotations to one source expression each, by its range. *)
let attached_annotations ?all_expressions ?innermost source typed annotations ~kind
    ~is_target ~description =
  Result.map
    ~f:
      (List.map ~f:(fun ((e : Typedtree.expression), annotation) ->
           ((e.exp_loc.loc_start.pos_cnum, e.exp_loc.loc_end.pos_cnum), annotation)))
    (attached_expressions ?all_expressions ?innermost source typed annotations ~kind
       ~is_target ~description)

(** [annotations] with the choices written after a call,
    [f (fun x -> ...) xs (*@ given inv seen = ... *)], targeting that call, as those of a
    proof outline do. *)
let choice_annotations source typed annotations =
  let inline (a : Annotation.t) =
    Poly.equal (Annotation.kind a) Annotation.Choices && Option.is_none a.outline
  in
  let is_target (e : Typedtree.expression) =
    match e.exp_desc with Texp_apply _ -> true | _ -> false
  in
  let* attached =
    attached_expressions source typed
      (List.filter annotations ~f:inline)
      ~kind:Annotation.Choices ~is_target
      ~description:"Choices must follow a call of a function with callback parameters"
  in
  let target (a : Annotation.t) =
    match List.find attached ~f:(fun (_, b) -> phys_equal a b) with
    | None -> a
    | Some ((call : Typedtree.expression), _) ->
        let outline =
          {
            Annotation.target = Some call.exp_loc;
            export = None;
            imports = [];
            lets = [];
            body_imports = [];
          }
        in
        { a with outline = Some outline }
  in
  Ok (List.map annotations ~f:target)

let linearization_annotations source typed annotations =
  let is_target (expression : Typedtree.expression) =
    match expression.exp_desc with
    (* A call of a function with an atomic contract can linearize as well. *)
    | Texp_apply ({ exp_desc = Texp_ident _; _ }, _) -> true
    | Texp_construct (_, { cstr_name = "()"; _ }, []) -> true
    | _ -> false
  in
  attached_annotations source typed annotations ~kind:Annotation.Linearization ~is_target
    ~description:"This annotation does not follow an atomic step, as Atomic.get t"

let initialization_annotations source typed annotations =
  let is_target (e : Typedtree.expression) =
    match e.exp_desc with
    | Texp_apply ({ exp_desc = Texp_ident (path, _, _); _ }, _) ->
        Option.exists (stdlib_name path) ~f:(String.equal "ref")
        || Option.exists (atomic_name path) ~f:(fun op ->
            List.mem [ "make"; "make_contended" ] op ~equal:String.equal)
    | Texp_record { fields; extended_expression = None; _ } ->
        Array.exists fields ~f:(fun (label, _) ->
            Poly.equal label.Data_types.lbl_mut Mutable)
    | _ -> false
  in
  attached_annotations source typed annotations ~kind:Annotation.Initializes ~is_target
    ~description:"This annotation must follow a fresh allocation"

let access_annotations ~libraries ?(checked = []) source typed annotations ~functions =
  let functions_list = functions in
  let functions =
    Path_bindings.of_list
      (List.concat_map functions ~f:(fun f ->
           List.map f.paths ~f:(fun path -> (path, ()))))
  in
  let functions =
    List.fold checked ~init:functions ~f:(fun functions path ->
        Path_bindings.add functions path ())
  in
  (* A call of a callback parameter calls its closure's procedure. *)
  let callbacks =
    List.concat_map functions_list ~f:(fun f ->
        let names =
          Option.value_map f.contract ~default:[] ~f:(fun c ->
              List.map (S.callback_parameters c) ~f:(fun p -> p.S.pid_str))
        in
        List.filter_map f.params ~f:(fun p ->
            match p.Typedtree.fp_kind with
            | Tparam_pat { pat_desc = Tpat_var (x, _, _); _ }
              when List.mem names (Ident.name x) ~equal:String.equal ->
                Some x
            | _ -> None))
  in
  let libraries = library_calls libraries in
  let is_target (e : Typedtree.expression) =
    match e.exp_desc with
    | Texp_apply ({ exp_desc = Texp_ident (Pident id, _, _); _ }, _)
      when List.mem callbacks id ~equal:Ident.same ->
        true
    | Texp_field (_, _, label) ->
        Poly.equal label.lbl_atomic Nonatomic
        && Array.exists label.lbl_all ~f:(fun field ->
            Poly.equal field.Data_types.lbl_mut Mutable)
    | Texp_setfield (_, _, label, _) ->
        Poly.equal label.lbl_mut Mutable && Poly.equal label.lbl_atomic Nonatomic
    | Texp_apply ({ exp_desc = Texp_ident (path, _, _); _ }, _) -> (
        Option.is_some (atomic_name path)
        (* A reference's reads and writes are those of its contents. *)
        || Option.exists (stdlib_name path) ~f:(fun op ->
            List.mem [ "!"; ":=" ] op ~equal:String.equal)
        || Option.exists (stdlib_array_function path) ~f:(fun operation ->
            List.mem
              [ "get"; "set"; "unsafe_get"; "unsafe_set" ]
              operation ~equal:String.equal)
        ||
        match Source.normalize_value_path e.exp_env ~at:e.exp_loc path with
        | Ok path ->
            Path_bindings.mem functions path
            || Path_bindings.mem libraries path
            || Option.exists (Domain_primitives.operation path) ~f:(function
                | Spawn | Join -> true)
            || Option.exists (Mutex_primitives.operation path) ~f:(function
              | Create | Lock | Unlock | Try_lock -> true
              | Protect -> false)
            || Option.is_some (Condition_primitives.operation path)
        | Error _ -> false)
    | _ -> false
  in
  attached_annotations source typed annotations ~kind:Annotation.Scope ~is_target
    ~description:
      "Ghost.scope must follow an ordinary field or array access, an Atomic access or a \
       checked procedure call"

(** The value paths that [body] refers to, with their locations. *)
let body_references body =
  let paths = ref [] in
  let expr iterator (e : Typedtree.expression) =
    (match e.exp_desc with
    | Texp_ident (path, _, _) -> paths := (e.exp_env, e.exp_loc, path) :: !paths
    | _ -> ());
    Tast_iterator.default_iterator.expr iterator e
  in
  let iterator = { Tast_iterator.default_iterator with expr } in
  iterator.expr iterator body;
  all !paths ~f:(fun (env, at, path) ->
      Result.map (Source.normalize_value_path env ~at path) ~f:(fun path -> (at, path)))

(** The functions of [funcs] that must be pure: those that contracts call or say are
    [pure], and the functions these call. *)
let pure_functions ?(required = []) (funcs : func list) =
  let* () =
    Result.all_unit
      (List.map funcs ~f:(fun f ->
           let clauses =
             Option.value_map f.contract ~default:[] ~f:(fun (c : S.contract) ->
                 c.requires @ c.ensures @ c.atomic_requires @ c.atomic_ensures @ c.variant
                 @ Option.value_map c.opens ~default:[] ~f:snd)
           in
           Result.all_unit
             (List.map clauses ~f:(fun term ->
                  Result.all_unit
                    (List.map
                       (term_references (contract_bound_names f) term)
                       ~f:(fun q ->
                         match Source.value_path f.environment q with
                         | Some (Path.Pdot _ as path)
                           when List.exists funcs ~f:(fun target ->
                                    (not (List.is_empty target.signature_sites))
                                    && (not
                                          (List.mem required target.id ~equal:Ident.same))
                                    && List.mem target.paths path ~equal:Path.same) ->
                             unsupported term.term_loc
                               "A specification call through a constrained module \
                                signature"
                         | Some _ | None -> Ok ()))))))
  in
  let referenced_in_contracts =
    List.concat_map funcs ~f:(fun f ->
        Option.value_map f.contract ~default:[] ~f:(fun (c : S.contract) ->
            List.concat_map
              (c.requires @ c.ensures @ c.variant
              @ Option.value_map c.opens ~default:[] ~f:snd)
              ~f:(fun t ->
                List.filter_map
                  (term_references (contract_bound_names f) t)
                  ~f:(Source.value_path f.environment))))
  in
  let seeds =
    List.filter funcs ~f:(fun f ->
        List.exists f.paths ~f:(fun path ->
            List.mem referenced_in_contracts path ~equal:Path.same)
        || List.mem required f.id ~equal:Ident.same
        || Option.exists f.contract ~f:(fun (c : S.contract) -> c.pure))
  in
  let is_in set f = List.exists set ~f:(fun g -> Ident.same g.id f.id) in
  let references body =
    let* references = body_references body in
    all references ~f:(fun (at, path) ->
        match path with
        | Path.Pdot _
          when List.exists funcs ~f:(fun target ->
                   (not (List.is_empty target.signature_sites))
                   && (not (List.mem required target.id ~equal:Ident.same))
                   && List.mem target.paths path ~equal:Path.same) ->
            unsupported at "A pure call through a constrained module signature"
        | _ -> Ok path)
  in
  let rec close set =
    let* called = all set ~f:(fun f -> references f.body) in
    let called = List.concat called in
    let added =
      List.filter funcs ~f:(fun f ->
          (not (is_in set f))
          && List.exists f.paths ~f:(fun path -> List.mem called path ~equal:Path.same))
    in
    if List.is_empty added then Ok set else close (set @ added)
  in
  close seeds

(** Whether the body of [f] has proof code, by [annotations]: then its function's contract
    is trusted, as its procedure proves it. *)
let has_proof_code (annotations : Annotation.t list) (f : func) =
  let ends =
    Option.value_map f.next ~default:f.loc.loc_end ~f:(fun next -> next.loc_start)
  in
  f.manual
  || List.exists annotations ~f:(fun annotation ->
      (match Annotation.kind annotation with Proof | Ghost | Scope -> true | _ -> false)
      && String.equal annotation.loc.loc_start.pos_fname f.loc.loc_start.pos_fname
      && annotation.loc.loc_start.pos_cnum >= f.loc.loc_start.pos_cnum
      && annotation.loc.loc_end.pos_cnum <= ends.pos_cnum)

(** Whether [f] calls itself, through the functions of [funcs]. *)
let recursive (funcs : func list) (f : func) =
  let rec reaches seen = function
    | [] -> Ok false
    | g :: rest ->
        let* called = body_references g.body in
        let called = List.map called ~f:snd in
        let callees =
          List.filter funcs ~f:(fun h ->
              List.exists h.paths ~f:(fun path -> List.mem called path ~equal:Path.same))
        in
        if List.exists callees ~f:(fun h -> Ident.same h.id f.id) then Ok true
        else
          let fresh =
            List.filter callees ~f:(fun h ->
                not (List.exists seen ~f:(fun s -> Ident.same s.id h.id)))
          in
          reaches (seen @ fresh) (rest @ fresh)
  in
  reaches [ f ] [ f ]

(** How a predicate is defined: by a body; as a direct invariant; as an invariant in terms
    of its state's fields; as a view of an invariant's state; or not at all. *)
type definition =
  | Abstract
  | Body of S.term
  | Direct_invariant of S.term
  | Invariant of {
      state : string;
      fields : S.state_field list;
      field_types : Types.type_expr list;
      parameter_types : Types.type_expr list;
      body : S.term;
      field_environment : Env.t;
      field_scope : Proof_scopes.scope option;
    }
  | View of { value : S.term }

(** [t], if it owns the entries of a field of the state [state] by index, as
    [forall i. g -> own s.cells.(i) v]: the index, the guard, the field and the value. *)
let chain_of ~state (t : S.term) =
  match t.term_desc with
  | Tquant (Tforall, [ (i, _) ], [], body) ->
      begin match spine (S.chain body) [] with
      | { term_desc = Tvar (Qid { pid_str = "->"; _ }); _ }, [ guard; owned ] ->
          begin match spine owned [] with
          | { term_desc = Tvar (Qid { pid_str = "own"; _ }); _ }, [ location; value ] ->
              begin match spine location [] with
              | ( { term_desc = Tvar (Qid { pid_str = "([])"; _ }); _ },
                  [
                    {
                      term_desc =
                        Tfield
                          ( { term_desc = Tvar (Qid { pid_str = s; _ }); _ },
                            Qid { pid_str = field; _ } );
                      _;
                    };
                    { term_desc = Tvar (Qid { pid_str = j; _ }); _ };
                  ] )
                when String.equal s state && String.equal j i.S.pid_str ->
                  Some (i, guard, field, value)
              | _ -> None
              end
          | _ -> None
          end
      | _ -> None
      end
  | _ -> None

(** The fields of the state [state] that [t] mentions, as [s.f]. *)
let rec state_fields ~state (t : S.term) =
  match t.term_desc with
  | Tfield ({ term_desc = Tvar (Qid { pid_str = s; _ }); _ }, Qid { pid_str = f; _ })
    when String.equal s state ->
      [ f ]
  | _ -> List.concat_map (subterms t) ~f:(state_fields ~state)

let rec mentions_own (t : S.term) =
  match t.term_desc with
  | Tvar (Qid { pid_str = "own"; _ }) -> true
  | _ -> List.exists (subterms t) ~f:mentions_own

(** The parts of [st]'s invariant, whose body is [body]: its conjuncts that own resources
    by quantifying, and the registrations of its pending fields. Only an invariant with a
    history has them, as its steps say how the existentials that the parts mention change.
*)
let invariant_parts types (st : structure) body =
  if not (has_history st) then []
  else
    let existential field = st.state ^ "_" ^ field in
    (* In the order of the invariant's existentials. *)
    let ordered uses =
      List.filter (invariant_existentials st) ~f:(List.mem uses ~equal:String.equal)
    in
    let contents field =
      match List.find st.fields ~f:(fun (f, _, _, _, _) -> String.equal f field) with
      | Some (_, _, _, t, _) -> (
          match Datatypes.desc types t with
          | Tconstr (_, [ atomic ], _) -> (
              match Datatypes.desc types atomic with
              | Tconstr (_, [ contents ], _) -> Atomics contents
              | _ -> Unknown)
          | _ -> Unknown)
      | None -> Unknown
    in
    let conjunct_parts =
      List.filter_mapi (conjuncts body) ~f:(fun n t ->
          let mentioned = List.map (state_fields ~state:st.state t) ~f:existential in
          match (chain_of ~state:st.state t, t.term_desc) with
          | Some (_, _, field, _), _
            when List.Assoc.mem st.chains field ~equal:String.equal ->
              Some
                {
                  part_pred = member_name st ("owns_" ^ field);
                  part_source = `Conjunct n;
                  part_uses =
                    ordered
                      (List.Assoc.find_exn st.chains field ~equal:String.equal
                      :: existential field :: mentioned);
                  part_owns = contents field;
                }
          | _, Tquant (Tforall, _, _, _) when mentions_own t ->
              Some
                {
                  part_pred = member_name st ("part_" ^ Int.to_string n);
                  part_source = `Conjunct n;
                  part_uses = ordered mentioned;
                  part_owns = Unknown;
                }
          | _ -> None)
    in
    let pending_parts =
      List.map st.pendings ~f:(fun p ->
          let helping_state, helping_key, _ = p.helping in
          {
            part_pred = pending_name st p "registrations";
            part_source = `Pending p.pending_field;
            part_uses =
              ordered
                (existential p.pending_field :: p.pending_on
                :: (Option.to_list p.pending_witness
                   @ List.concat_map st.chains ~f:(fun (field, index) ->
                       [ index; existential field ])
                   @ List.map
                       (state_fields ~state:helping_state helping_key)
                       ~f:existential));
            part_owns = Ghost;
          })
    in
    conjunct_parts @ pending_parts

(** The members generated for the state of [st]: the state of its growing fields as a data
    type and its order, with transitivity; and, if it has a history, the history as a
    resource algebra in the encoding [history], with what defines it, its ghost field, and
    lemmas taking snapshots of the history and growing it. *)
let structure_members ~(history : History.encoding) types (st : structure) ~at :
    (R.Member.t list, error) Result.t =
  let l = loc at in
  let n x = R.Name.make ~loc:l x in
  let qn m x = generated_module_member ~loc:l m x in
  let var x = R.Expr.var ~loc:l (n x) in
  let call f args = R.Expr.call ~loc:l f args in
  let bin op a b = R.Expr.binary ~loc:l op a b in
  let state_module = module_name st "state" in
  let state_type = R.Type.named ~loc:l (qn state_module "T") [] in
  let decl x t = R.Var.make ~loc:l (ident ~loc:l x) t in
  let length s = call (qn "Seq" "length") [ s ] in
  let extends a b = call (qualified_name ~loc:l (member_name st "extends")) [ a; b ] in
  let order_module = module_name st "order"
  and set_module = module_name st "states"
  and history_module = module_name st "history" in
  let elements = history_elements ~loc:l history st in
  let history_field = member_name st "history" in
  let* structure_typ = Datatypes.typ types ~at st.structure_type in
  let* anchored =
    match anchor_location types st.structure_type with
    | Some at ->
        Ok
          (fun e ->
            R.Expr.field ~loc:l (at ~loc:l e) (qualified_name ~loc:l history_field))
    | None ->
        error at "The structure of a state is a reference: an atomic, a ref or a record"
  in
  let state_data =
    R.Member.module_ ~loc:l
      (generated_ident ~loc:l state_module)
      [
        R.Member.type_ ~loc:l (ident ~loc:l "T")
          (Some
             (R.Type.data ~loc:l
                [
                  R.Type.variant ~loc:l (ident ~loc:l "state")
                    (List.filter_map st.fields ~f:(fun (f, _, typ, _, grows) ->
                         Option.some_if grows (ident ~loc:l f, typ)));
                ]));
      ]
  in
  (* Sequences grow by prefix, pending calls by inclusion, integers by <=. *)
  let order =
    let a = var "a" and b = var "b" in
    let field e f = R.Expr.field ~loc:l e (n f) in
    let grows =
      List.filter_map st.fields ~f:(fun (f, _, _, t, grows) ->
          if not grows then None
          else
            match Datatypes.desc types t with
            | Tconstr (p, [ _ ], _)
              when Option.exists (Datatypes.find types p) ~f:Datatypes.is_sequence ->
                Some
                  (bin And
                     (bin Leq (length (field a f)) (length (field b f)))
                     (bin Eq (field a f)
                        (R.Expr.slice_to ~loc:l (field b f) (length (field a f)))))
            | _ when List.exists st.pendings ~f:(fun p -> String.equal p.pending_field f)
              ->
                Some (bin Subseteq (field a f) (field b f))
            | _ -> Some (bin Leq (field a f) (field b f)))
    in
    Option.value (List.reduce grows ~f:(bin And)) ~default:(R.Expr.bool ~loc:l true)
  in
  (* For the monotone encoding: sequences are compatible if one is a prefix of the other,
     and join to the longer one; pending calls join to their union, integers to their
     maximum. *)
  let compat, join =
    let a = var "a" and b = var "b" in
    let field e f = R.Expr.field ~loc:l e (n f) in
    let parts =
      List.filter_map st.fields ~f:(fun (f, _, _, t, grows) ->
          if not grows then None
          else
            let x = field a f and y = field b f in
            match Datatypes.desc types t with
            | Tconstr (p, [ _ ], _)
              when Option.exists (Datatypes.find types p) ~f:Datatypes.is_sequence ->
                let shorter = bin Leq (length x) (length y) in
                Some
                  ( Some
                      (R.Expr.ite ~loc:l shorter
                         (bin Eq x (R.Expr.slice_to ~loc:l y (length x)))
                         (bin Eq y (R.Expr.slice_to ~loc:l x (length y)))),
                    R.Expr.ite ~loc:l shorter y x )
            | _ when List.exists st.pendings ~f:(fun p -> String.equal p.pending_field f)
              ->
                Some (None, bin Union x y)
            | _ -> Some (None, R.Expr.ite ~loc:l (bin Leq x y) y x))
    in
    ( Option.value
        (List.reduce (List.filter_map parts ~f:fst) ~f:(bin And))
        ~default:(R.Expr.bool ~loc:l true),
      call (qn state_module "state") (List.map parts ~f:snd) )
  in
  let func name formals ret body =
    R.Member.callable
      (R.Callable.func ~loc:l ~formals
         ~returns:[ decl "ret" ret ]
         (generated_ident ~loc:l name) (Some body))
  in
  let lemma ?auto ?triggers name formals ~requires ~ensures body =
    R.Member.callable
      (R.Callable.proc ~loc:l ~kind:Lemma ?auto ~formals
         ~requires:(List.map requires ~f:R.Spec.make)
         ~ensures:(List.map ensures ~f:(R.Spec.make ?triggers))
         (generated_ident ~loc:l name) (Some body))
  in
  let fpu location a b = R.Stmt.call ~loc:l (call (n "fpu") [ location; a; b ]) in
  let order_function name ret body =
    R.Member.callable
      (R.Callable.func ~loc:l
         ~formals:
           [
             decl "a" (R.Type.named ~loc:l (n "T") []);
             decl "b" (R.Type.named ~loc:l (n "T") []);
           ]
         ~returns:[ decl "ret" ret ]
         (ident ~loc:l name) (Some body))
  in
  let instance name ~def =
    R.Member.instance ~loc:l ~def:(name, def) (generated_ident ~loc:l history_module) name
  in
  (* The history's resource algebra, and what defines it. *)
  let algebra =
    match history with
    | Sets ->
        let library = R.Name.make ~loc:l ~path:[ "Library" ] in
        [
          func (member_name st "states")
            [ decl "s" state_type ]
            (R.Type.set ~loc:l state_type)
            (R.Expr.set_compr ~loc:l (decl "e" state_type) (extends (var "e") (var "s")));
          R.Member.instance ~loc:l
            ~def:(library "SetRA", [ state_type ])
            (generated_ident ~loc:l set_module)
            (library "SetRA");
          instance (library "Auth")
            ~def:[ R.Type.named ~loc:l (qualified_name ~loc:l set_module) [] ];
        ]
    | Monotone ->
        [
          R.Member.module_ ~loc:l
            ~implements:[ (n Monotone_history.order_interface, []) ]
            (generated_ident ~loc:l order_module)
            ([
               R.Member.type_ ~loc:l ~rep:true (ident ~loc:l "T") (Some state_type);
               order_function "le" (R.Type.bool ~loc:l) (extends (var "a") (var "b"));
               order_function "compat" (R.Type.bool ~loc:l) compat;
               order_function "join" (R.Type.named ~loc:l (n "T") []) join;
             ]
            @ Monotone_history.laws R.Callable.Lemma);
          instance (n Monotone_history.algebra)
            ~def:[ R.Type.named ~loc:l (qualified_name ~loc:l order_module) [] ];
        ]
  in
  let x = var "x" and s = var "s" and s1 = var "s1" and s2 = var "s2" in
  let history = anchored x in
  Ok
    ([
       state_data;
       func (member_name st "extends")
         [ decl "a" state_type; decl "b" state_type ]
         (R.Type.bool ~loc:l) order;
       (* Triggered by two steps of the order, as Z3 would choose, but fixed. *)
       lemma ~auto:true
         ~triggers:[ [ extends (var "a") (var "b"); extends (var "b") (var "c") ] ]
         (member_name st "extends_trans")
         [ decl "a" state_type; decl "b" state_type; decl "c" state_type ]
         ~requires:[ bin And (extends (var "a") (var "b")) (extends (var "b") (var "c")) ]
         ~ensures:[ extends (var "a") (var "c") ]
         [];
     ]
    @ (if not (has_history st) then []
       else
         algebra
         @ [
             R.Member.field ~loc:l ~ghost:true
               (generated_ident ~loc:l history_field)
               (R.Type.named ~loc:l (qualified_name ~loc:l history_module) []);
             (* Takes note of the current state. *)
             lemma (member_name st "snapshot")
               [ decl "x" structure_typ; decl "s" state_type ]
               ~requires:[ R.Expr.own ~loc:l [ history; elements.auth s ] ]
               ~ensures:[ R.Expr.own ~loc:l [ history; elements.auth_frag s s ] ]
               [ fpu history (elements.auth s) (elements.auth_frag s s) ];
             (* Moves the history on to a state that extends the current one. *)
             lemma (member_name st "learn")
               [ decl "x" structure_typ; decl "s1" state_type; decl "s2" state_type ]
               ~requires:
                 [
                   bin And
                     (R.Expr.own ~loc:l [ history; elements.auth s1 ])
                     (extends s1 s2);
                 ]
               ~ensures:[ R.Expr.own ~loc:l [ history; elements.full s2 ] ]
               [ fpu history (elements.auth s1) (elements.full s2) ];
             (* A snapshot precedes the current state. *)
             (let t = var "t" in
              let both = R.Expr.own ~loc:l [ history; elements.auth_frag t s ] in
              lemma (member_name st "observe")
                [ decl "x" structure_typ; decl "s" state_type; decl "t" state_type ]
                ~requires:[ both ]
                ~ensures:[ both; extends s t ]
                []);
           ])
    @ List.map st.chains ~f:(fun (field, _) ->
        (* A later state keeps the entries of an earlier one at their positions. *)
        let t = var "t" and k = var "k" in
        let entries e = R.Expr.field ~loc:l e (n field) in
        let within e =
          bin And (bin Leq (R.Expr.int ~loc:l 0) k) (bin Lt k (length (entries e)))
        in
        lemma
          (member_name st ("kept_" ^ field))
          [ decl "s" state_type; decl "t" state_type; decl "k" (R.Type.int ~loc:l) ]
          ~requires:[ bin And (extends s t) (within s) ]
          ~ensures:
            [
              bin And (within t)
                (bin Eq
                   (R.Expr.index ~loc:l (entries t) k)
                   (R.Expr.index ~loc:l (entries s) k));
            ]
          []))

(** The views that bind the implicit parameters of the function [f] in its atomic
    precondition, as [queue q xs]: the parameter, the view and its ghost field. *)
let view_bindings env (f : func) =
  let atomic_requires =
    Option.value_map f.contract ~default:[] ~f:(fun c -> c.atomic_requires)
  in
  List.filter_map (List.concat_map atomic_requires ~f:conjuncts) ~f:(fun t ->
      match spine t [] with
      | { term_desc = Tvar q; _ }, args ->
          let key = logical_key env q in
          let v = key in
          begin match
            ( List.Assoc.find env.ctx.given.shared.views v ~equal:String.equal,
              List.last args )
          with
          | Some field, Some { term_desc = Tvar (Qid { pid_str = x; _ }); _ } ->
              Some (x, v, field)
          | _ -> None
          end
      | _ -> None)

(** [t] without the applications of predicates in its conjunctions. *)
let rec without_predicates env (t : S.term) : S.term =
  match spine (S.chain t) [] with
  | ({ term_desc = Tvar (Qid { pid_str = "&&" | "/\\"; _ }); _ } as op), [ a; b ] ->
      let a = without_predicates env a and b = without_predicates env b in
      S.mk_term (Tapply (S.mk_term (Tapply (op, a)) t.term_loc, b)) t.term_loc
  | { term_desc = Tvar q; _ }, _
    when List.Assoc.mem env.ctx.given.preds (logical_key env q) ~equal:String.equal
         || String.equal (qualid_key q) "own" ->
      S.mk_term Ttrue t.term_loc
  | _ -> t

(** The members of the pending field [p] of [st], whose calls of [helped], the procedure
    [helped_proc], wait: the ghost fields of a registration, the predicate holding its
    call's update until the call retires, committed with the result once helped, and the
    lemma helping the registrations waiting on a key. *)
let pending_members ctx (st : structure) (p : pending) (helped : func) ~helped_proc
    ~helped_declaration =
  let at = st.at in
  let l = loc at in
  let n x = R.Name.make ~loc:l x in
  let var x = R.Expr.var ~loc:l (n x) in
  let bin op a b = R.Expr.binary ~loc:l op a b in
  let field e f = R.Expr.field ~loc:l e (qualified_name ~loc:l (pending_name st p f)) in
  let half e f v = R.Expr.own ~loc:l [ field e f; v; R.Expr.real ~loc:l 0.5 ] in
  let decl ?(ghost = false) x t = R.Var.make ~loc:l ~ghost (ident ~loc:l x) t in
  let open State.Syntax in
  let* key_typ = State.typ ctx ~at p.key_type in
  let bool_typ = R.Type.bool ~loc:l and ref_typ = R.Type.ref ~loc:l in
  let* params =
    State.all st.params ~f:(fun (x, t) ->
        let+ typ = State.typ ctx ~at t in
        (x, t, decl x typ))
  in
  let args = List.map params ~f:(fun (x, _, _) -> var x) in
  let* result_name, arg_names =
    State.of_result
      (contract_names helped
         (Option.bind helped.contract ~f:(fun c -> c.header))
         (List.length helped.params))
  in
  let env =
    {
      ctx;
      var_types = List.map params ~f:(fun (x, t, _) -> (x, t));
      logical_definition = false;
      data = ctx.given.types;
      funcs = ctx.given.spec_funcs;
      vars = List.map params ~f:(fun (x, _, _) -> (x, Raven x));
    }
  in
  (* The arguments of the helped calls' updates, by the helped function's parameters, as
     the structure's: those parameters themselves, or for a function taking the
     structure as a ghost parameter, its field that a precondition makes a parameter,
     and a copy's witness, its constructor. *)
  let same_parameters = List.length helped.params = List.length params in
  let* helped_args =
    if same_parameters then
      State.return
        (List.map2_exn arg_names params ~f:(fun name (x, t, _) -> (name, var x, t)))
    else
      let structure = match params with [ (x, _, _) ] -> Some x | _ -> None in
      let ghosts = List.map (ghost_params helped) ~f:(fun (id, _) -> id.S.pid_str) in
      let requires =
        Option.value_map helped.contract ~default:[] ~f:(fun c -> c.requires)
      in
      let field_of name =
        List.find_map requires ~f:(fun t ->
            match spine (S.chain t) [] with
            | ( { term_desc = Tvar (Qid { pid_str = "=="; _ }); _ },
                [
                  { term_desc = Tvar (Qid { pid_str = x; _ }); _ };
                  ({ term_desc = Tfield ({ term_desc = Tvar (Qid g); _ }, _); _ } as field);
                ] )
              when String.equal x name && List.mem ghosts g.pid_str ~equal:String.equal ->
                Some (g.pid_str, field)
            | _ -> None)
      in
      let* regular =
        State.all (List.zip_exn arg_names helped.params) ~f:(fun (name, param) ->
            let pattern_type =
              match param.Typedtree.fp_kind with
              | Tparam_pat p | Tparam_optional_default (p, _) -> Some p.pat_type
            in
            match (name, pattern_type, structure) with
            | Some name, Some t, _
              when Option.exists helped.universal ~f:(fun u ->
                       String.equal name (Ident.name u.witness)) ->
                (* A universal procedure's call is at the registration's witness. *)
                State.return (Some name, var "w", t)
            | Some name, Some _, Some structure ->
                begin match field_of name with
                | Some (ghost, field) ->
                    let env = bind env ghost (Raven structure) in
                    let env =
                      {
                        env with
                        var_types = (ghost, List.hd_exn st.params |> snd) :: env.var_types;
                      }
                    in
                    let* value = formula env field in
                    let+ t =
                      State.of_result
                        (Report.expect ~at "The type of a helped call's argument"
                           (term_type env field))
                    in
                    (Some name, value, t)
                | None ->
                    State.of_result
                      (unsupported helped.loc
                         "Helping a function with a parameter that is neither the \
                          structure nor its field")
                end
            | _ ->
                State.of_result
                  (unsupported helped.loc
                     "Helping a function whose parameters are not those of the \
                      structure's invariant"))
      in
      let ghost =
        List.map ghosts ~f:(fun name ->
            (Some name, var (Option.value_exn structure), List.hd_exn st.params |> snd))
      in
      State.return (regular @ ghost)
  in
  (* The update's arguments, and the results it commits with: the result, and for a
     function that may raise, no exception. *)
  let tuple = function [ e ] -> e | es -> R.Expr.tuple ~loc:l es in
  let au_args = [ tuple (List.map helped_args ~f:(fun (_, value, _) -> value)) ] in
  let* outcome_typ = State.typ ctx ~at outcome_type in
  let returned v =
    if Option.exists helped.contract ~f:raising_contract then
      tuple [ v; no_exception ~loc:l outcome_typ ]
    else v
  in
  let _, _, helped_result = p.helping in
  (* A result that depends on the key's contents after the helping action is stored in
     the registration, as the invariant relates it to them. *)
  let carried = Option.is_some helped_result.contents in
  let* contents_typ =
    let* contents = State.of_result (key_contents ctx.given.types ~at p.key_type) in
    State.typ ctx ~at contents
  in
  (* A universal procedure's result is the case of the registration's witness, [w] in
     the registration and [ws] of it in the helping lemma. *)
  let universal_at witness =
    State.of_result (pending_universal ctx.given.types ~at st p witness)
  in
  let* universal = universal_at (var "w") in
  let* result, result_type =
    helped_value ?universal env ~at ~key_type:p.key_type helped_result (var "contents")
  in
  let* universal_at_hc = universal_at (R.Expr.index ~loc:l (var "ws") (var "hc")) in
  let* result_at_hc, _ =
    helped_value ?universal:universal_at_hc env ~at ~key_type:p.key_type helped_result
      (var "contents")
  in
  let* witness_decl =
    match (p.pending_witness, p.universal) with
    | Some _, Some (_, _, witness_type) ->
        let+ typ = State.typ ctx ~at witness_type in
        Some typ
    | _ -> State.return None
  in
  let* result_typ = State.typ ctx ~at result_type in
  let* helped_proc =
    if same_parameters then
      let occurrence =
        List.fold_right st.params ~init:result_type ~f:(fun (_, argument) result ->
            Btype.newgenty
              (Tarrow
                 (Nolabel, Btype.newgenty (Tpoly (argument, [])), result, Types.commu_ok)))
      in
      State.polymorphic_call ctx ~at ~path:(List.hd_exn helped.paths)
        ~declaration:helped_declaration ~occurrence ~target:helped_proc
    else
      (* Its instance at the structure's type arguments, which its variables are. *)
      match
        ( Path_bindings.find ctx.given.polymorphic_functions (List.hd_exn helped.paths),
          Datatypes.desc ctx.given.types (List.hd_exn st.params |> snd) )
      with
      | None, _ -> State.return helped_proc
      | Some worker, Tconstr (_, arguments, _)
        when List.length arguments = List.length worker.scheme.variables ->
          let+ instance = State.value_instance ctx ~at ~target:worker.name ~arguments in
          instance ^ "." ^ (Qualified_name.of_string helped_proc).name
      | Some _, _ ->
          State.of_result
            (unsupported helped.loc
               "Helping a generic function whose type parameters are not the structure's")
  in
  let token_typ = R.Type.atomic_token ~loc:l (qualified_name ~loc:l helped_proc) in
  let registration = pending_name st p "registration" in
  (* The registration of [hc], whose call has the witness [ws] of [hc] if any. *)
  let registration_args hc =
    (hc :: args)
    @ Option.value_map witness_decl ~default:[] ~f:(fun _ ->
        [ R.Expr.index ~loc:l (var "ws") hc ])
  in
  let registered hc =
    R.Expr.call ~loc:l (qualified_name ~loc:l registration) (registration_args hc)
  in
  let fields =
    [
      ("watched", key_typ);
      ("linked", bool_typ);
      ("token", token_typ);
      ("retired", bool_typ);
    ]
    @ (if carried then [ ("result", result_typ) ] else [])
    @ Option.value_map witness_decl ~default:[] ~f:(fun typ -> [ ("witness", typ) ])
  in
  let ghost_fields =
    List.map fields ~f:(fun (f, t) ->
        R.Member.field ~loc:l ~ghost:true (generated_ident ~loc:l (pending_name st p f)) t)
  in
  (* The registration of a call: its update until it retires, committed once helped. *)
  let hc = var "hc" in
  (* A carried result: all of it until linked, half of it after, with the invariant's
     half relating it to the key's contents. *)
  let committed, stored =
    if carried then
      ( var "res",
        [
          R.Expr.ite ~loc:l (var "l")
            (half hc "result" (var "res"))
            (R.Expr.own ~loc:l [ field hc "result"; var "res"; R.Expr.real ~loc:l 1.0 ]);
        ] )
    else (result, [])
  in
  let registration_pred =
    R.Callable.func ~loc:l ~kind:Pred
      ~formals:
        ((decl "hc" ref_typ :: List.map params ~f:(fun (_, _, d) -> d))
        @ Option.value_map witness_decl ~default:[] ~f:(fun typ -> [ decl "w" typ ]))
      (generated_ident ~loc:l registration)
      (Some
         (R.Expr.exists ~loc:l
            ([ decl "tok" token_typ; decl "l" bool_typ; decl "r" bool_typ ]
            @ if carried then [ decl "res" result_typ ] else [])
            (List.reduce_exn ~f:(bin And)
               ([
                  half hc "token" (var "tok");
                  half hc "linked" (var "l");
                  half hc "retired" (var "r");
                ]
               @ stored
               @ [
                   R.Expr.ite ~loc:l (var "r") (R.Expr.bool ~loc:l true)
                     (R.Expr.ite ~loc:l (var "l")
                        (R.Expr.au_commit ~loc:l
                           (qualified_name ~loc:l helped_proc)
                           ((var "tok" :: au_args) @ [ returned committed ]))
                        (R.Expr.au ~loc:l
                           (qualified_name ~loc:l helped_proc)
                           (var "tok" :: au_args)));
                 ]))))
  in
  (* The values of the structure's views, which the helped function's implicit
     parameters are bound to by its atomic precondition. *)
  let* scope_env = scope_env ctx in
  let bindings = view_bindings scope_env helped in
  let* () =
    if List.length bindings <= 1 then State.return ()
    else
      State.of_result
        (unsupported helped.loc "Helping a function with several implicit parameters")
  in
  let* view_values =
    State.all st.views ~f:(fun ((v : S.predicate), _) ->
        let v = v.pred_name.pid_str in
        let* t =
          match List.Assoc.find ctx.given.preds v ~equal:String.equal with
          | Some (_, types) when not (List.is_empty types) ->
              State.return (List.last_exn types)
          | _ -> State.of_result (error at (Printf.sprintf "The view %s has no value" v))
        in
        let+ typ = State.typ ctx ~at t in
        let view_field = view_field_in ctx.given.shared v in
        ("view_" ^ v, v, view_field, t, typ))
  in
  let anchored e =
    match anchor_location ctx.given.types st.structure_type with
    | Some at -> at ~loc:l e
    | None -> e
  in
  let structure = List.hd_exn args in
  let view_owned =
    List.map view_values ~f:(fun (x, _, view_field, _, _) ->
        View_storage.own ~loc:l ~field:view_field (anchored structure) (var x) 0.5)
  in
  (* The helped function's atomic postcondition, for the result, without its predicates. *)
  (* The postconditions for a call whose witness is [witness], with the result [result];
     a universal procedure's result is read by case, as its index type. *)
  let posts_at ~witness ~result =
    let post_env =
      List.fold view_values
        ~init:
          (List.fold helped_args ~init:env ~f:(fun env (name, value, t) ->
               match name with
               | Some name ->
                   let value =
                     if
                       Option.exists helped.universal ~f:(fun u ->
                           String.equal name (Ident.name u.witness))
                     then witness
                     else value
                   in
                   {
                     (bind env name (Value value)) with
                     var_types = (name, t) :: env.var_types;
                   }
               | None -> env))
        ~f:(fun env (x, v, _, t, _) ->
          match List.find bindings ~f:(fun (_, w, _) -> String.equal v w) with
          | Some (implicit, _, _) ->
              {
                (bind env implicit (Raven x)) with
                var_types = (implicit, t) :: env.var_types;
              }
          | None -> env)
    in
    let post_env =
      match helped.universal with
      | Some u ->
          (* Read by case, with the constructors of the scope of its contract. *)
          {
            (bind post_env result_name (Value result)) with
            var_types = (result_name, helped.body.exp_type) :: post_env.var_types;
            ctx =
              {
                post_env.ctx with
                given =
                  {
                    post_env.ctx.given with
                    universal_result = Some u.result;
                    env = helped.environment;
                  };
              };
          }
      | None ->
          {
            (bind post_env result_name (Value result)) with
            var_types = (result_name, result_type) :: post_env.var_types;
          }
    in
    State.all
      (Option.value_map helped.contract ~default:[] ~f:(fun c -> c.atomic_ensures))
      ~f:(fun t -> formula post_env (without_predicates scope_env t))
  in
  let+ posts =
    posts_at ~witness:(R.Expr.index ~loc:l (var "ws") (var "hc")) ~result:result_at_hc
  in
  let c = var "c" and regs = var "regs" and on = var "on" and ls = var "ls" in
  let each body =
    R.Expr.forall ~loc:l [ decl "hc" ref_typ ] (bin Impl (bin In hc regs) body)
  in
  let waits_on_c = bin Eq (R.Expr.index ~loc:l on hc) c in
  let help = pending_name st p "help" in
  let call f es = R.Stmt.call ~loc:l (R.Expr.call ~loc:l (qualified_name ~loc:l f) es) in
  let local ?init x t = R.Stmt.local ~loc:l ~ghost:true ?init ~typ:t (ident ~loc:l x) in
  (* Opening a helped call's update, with the values of its implicit parameters, and
     committing it with the result. *)
  let bound =
    List.filter view_values ~f:(fun (_, v, _, _, _) ->
        List.exists bindings ~f:(fun (_, w, _) -> String.equal v w))
  in
  let opened_values = List.map bound ~f:(fun (x, _, _, _, _) -> var (x ^ "_1")) in
  let view_uses use =
    List.map bound ~f:(fun (x, v, _, _, _) ->
        let raven, _ = List.Assoc.find_exn ctx.given.preds v ~equal:String.equal in
        use ~loc:l (qualified_name ~loc:l raven) (args @ [ var (x ^ "_1") ]))
  in
  let commit =
    List.concat_map bound ~f:(fun (x, _, _, _, typ) -> local (x ^ "_1") typ)
    @ [
        (match opened_values with
        | [] -> call "openAU" (var "tok" :: au_args)
        | _ ->
            R.Stmt.assign ~loc:l opened_values
              (R.Stmt.expr_rhs (R.Expr.call ~loc:l (n "openAU") (var "tok" :: au_args))));
      ]
    @ view_uses (fun ~loc p args -> R.Stmt.unfold ~loc p args)
    @ view_uses (fun ~loc p args -> R.Stmt.fold ~loc p args)
    @ [ call "commitAU" ((var "tok" :: au_args) @ [ returned result ]) ]
  in
  let body =
    [
      R.Stmt.if_ ~loc:l
        (bin Neq regs (R.Expr.set ~loc:l []))
        (local "hc" ref_typ
           ~init:(R.Stmt.expr_rhs (R.Expr.call ~loc:l (n "choose") [ regs ]))
        @ [
            call help
              (args @ [ c ]
              @ (if carried then [ var "contents" ] else [])
              @ List.map view_values ~f:(fun (x, _, _, _, _) -> var x)
              @ [ R.Expr.call ~loc:l (n "--") [ regs; R.Expr.set ~loc:l [ hc ] ]; on; ls ]
              @ Option.value_map witness_decl ~default:[] ~f:(fun _ -> [ var "ws" ]));
            R.Stmt.if_ ~loc:l waits_on_c
              (local "tok" token_typ @ local "r" bool_typ
              @ Option.value_map witness_decl ~default:[] ~f:(fun typ ->
                  local "w" typ
                    ~init:(R.Stmt.expr_rhs (R.Expr.index ~loc:l (var "ws") hc)))
              @ [
                  R.Stmt.unfold ~loc:l
                    ~witnesses:
                      [ (ident ~loc:l "tok", var "tok"); (ident ~loc:l "r", var "r") ]
                    (qualified_name ~loc:l registration)
                    (registration_args hc);
                  R.Stmt.if_ ~loc:l (R.Expr.not_ ~loc:l (var "r")) commit [];
                ]
              @ (if carried then
                   [ R.Stmt.assign ~loc:l [ field hc "result" ] (R.Stmt.expr_rhs result) ]
                 else [])
              @ [
                  R.Stmt.assign ~loc:l
                    [ field hc "linked" ]
                    (R.Stmt.expr_rhs (R.Expr.bool ~loc:l true));
                  R.Stmt.fold ~loc:l
                    ~witnesses:
                      ([
                         (ident ~loc:l "tok", var "tok");
                         (ident ~loc:l "l", R.Expr.bool ~loc:l true);
                         (ident ~loc:l "r", var "r");
                       ]
                      @ if carried then [ (ident ~loc:l "res", result) ] else [])
                    (qualified_name ~loc:l registration)
                    (registration_args hc);
                ])
              [];
          ])
        [];
    ]
  in
  let help_lemma =
    R.Callable.proc ~loc:l ~kind:Lemma
      ~formals:
        (List.map params ~f:(fun (_, _, d) -> d)
        @ [ decl "c" key_typ ]
        @ (if carried then [ decl "contents" contents_typ ] else [])
        @ List.map view_values ~f:(fun (x, _, _, _, typ) -> decl x typ)
        @ [
            decl "regs" (R.Type.fin_set ~loc:l ref_typ);
            decl "on" (R.Type.map ~loc:l ref_typ key_typ);
            decl "ls" (R.Type.map ~loc:l ref_typ bool_typ);
          ]
        @ Option.value_map witness_decl ~default:[] ~f:(fun typ ->
            [ decl "ws" (R.Type.map ~loc:l ref_typ typ) ]))
      ~requires:
        (List.map view_owned ~f:R.Spec.make
        @ [
            (* The helped calls' atomic postconditions hold if some call waits on [c]. *)
            R.Spec.make
              (each
                 (List.reduce_exn ~f:(bin And)
                    ([
                       half hc "linked" (R.Expr.index ~loc:l ls hc);
                       registered hc;
                       bin Impl waits_on_c
                         (R.Expr.not_ ~loc:l (R.Expr.index ~loc:l ls hc));
                     ]
                    @ List.map posts ~f:(bin Impl waits_on_c))));
          ])
      ~ensures:
        (List.map view_owned ~f:R.Spec.make
        @ [
            R.Spec.make
              (each
                 (List.reduce_exn ~f:(bin And)
                    ([
                       half hc "linked" (bin Or (R.Expr.index ~loc:l ls hc) waits_on_c);
                       registered hc;
                     ]
                    @
                    if carried then
                      [
                        R.Expr.ite ~loc:l waits_on_c
                          (half hc "result" result_at_hc)
                          (R.Expr.bool ~loc:l true);
                      ]
                    else [])));
          ])
      ~decreases:[ regs ] (generated_ident ~loc:l help) (Some body)
  in
  ghost_fields @ [ R.Member.callable registration_pred; R.Member.callable help_lemma ]

(** The parameters of [p], with the OCaml types [param_types], and the environment of the
    predicate's body. *)
let pred_params ctx ~at (p : S.predicate) param_types =
  let open State.Syntax in
  let l = loc at in
  let+ params =
    State.all (List.zip_exn p.pred_params param_types) ~f:(fun ((id, _), t) ->
        let* typ = State.typ ctx ~at t in
        let+ raven = State.fresh id.S.pid_str in
        (id.pid_str, raven, t, R.Var.make ~loc:(loc id.pid_loc) (ident ~loc:l raven) typ))
  in
  let env =
    {
      ctx;
      var_types = List.map params ~f:(fun (x, _, t, _) -> (x, t));
      logical_definition = false;
      data = ctx.given.types;
      funcs = ctx.given.spec_funcs;
      vars = List.map params ~f:(fun (x, raven, _, _) -> (x, Raven raven));
    }
  in
  (params, env)

type checked_operation = {
  operation_binding : Module_inventory.checked_binding;
  operation_signature : Module_inventory.signature_value;
  operation_contract : S.contract option;
  operation_name : string;
  operation_member : string;
  operation_paths : Path.t list;
  operation_worker : Polymorphic_functions.t option;
}

type resource_signature = {
  resource_paths : Path.t list;
  resource_declaration : S.predicate;
  resource_backend : string;
  resource_types : Types.type_expr list;
  resource_raw_types : Types.type_expr list;
}

type checked_view = {
  view_binding : Module_inventory.checked_binding;
  view_key : string;
  view_resources : (Module_inventory.signature_resource * resource_signature) list;
  view_source_substitution : Subst.t;
  view_actual_substitution : Subst.t;
  view_types : Datatypes.t list;
}

let checked_type_substitution ?(substitution = Subst.identity) binding path =
  let substitution =
    List.fold binding.Module_inventory.expected.signature_ghost_modules ~init:substitution
      ~f:(fun substitution (name, formal) ->
        let resource = formal.Module_inventory.ghost_resource in
        let owner = Subst.module_path substitution (Path.Pdot (path, name)) in
        let substitution = Subst.add_module resource.resource_id owner substitution in
        List.fold resource.resource_type_members ~init:substitution
          ~f:(fun substitution (member, id, _) ->
            Subst.add_type id (Path.Pdot (owner, String.uncapitalize member)) substitution))
  in
  List.fold binding.Module_inventory.expected.signature_types ~init:substitution
    ~f:(fun substitution (name, declaration) ->
      Subst.add_type declaration.Typedtree.typ_id
        (Subst.module_path substitution (Path.Pdot (path, name)))
        substitution)

let checked_raw_types ?(dependencies = []) types binding =
  let rec referenced_paths (seen, paths) typ =
    let id = Types.get_id typ in
    if Set.mem seen id then (seen, paths)
    else
      let seen = Set.add seen id in
      let paths =
        match Types.get_desc typ with Tconstr (path, _, _) -> path :: paths | _ -> paths
      in
      Btype.fold_type_expr referenced_paths (seen, paths) typ
  in
  let _, dependencies =
    List.fold
      (dependencies
      @ List.map binding.Module_inventory.expected.signature_values
          ~f:(fun (_, signature) ->
            signature.Module_inventory.declaration.val_val.val_type))
      ~init:(Set.empty (module Int), [])
      ~f:referenced_paths
  in
  let aliases =
    List.map binding.Module_inventory.expected.signature_ghost_modules
      ~f:(fun (_, formal) ->
        let resource = formal.Module_inventory.ghost_resource in
        {
          resource.resource_descriptor with
          Datatypes.alias =
            Some (Subst.type_expr binding.parameter_substitution resource.resource_type);
        })
  in
  aliases
  @ List.map types ~f:(fun data ->
      let paths =
        List.filter_map binding.Module_inventory.expected.signature_types
          ~f:(fun (name, declaration) ->
            if Datatypes.declares data (Path.Pdot (binding.actual_path, name)) then
              Some (Path.Pident declaration.Typedtree.typ_id)
            else None)
      in
      let dependencies =
        List.filter dependencies ~f:(fun path ->
            Datatypes.declares data (Subst.type_path binding.parameter_substitution path))
      in
      Datatypes.with_paths data (paths @ dependencies))

(** Whether [signature] takes a function: a functor argument provides it directly, under
    the module type's contract. *)
let higher_order (signature : Module_inventory.signature_value) =
  let rec is_arrow typ =
    match Types.get_desc typ with
    | Types.Tarrow _ -> true
    | Tpoly (typ, []) -> is_arrow typ
    | _ -> false
  in
  List.exists
    (Callback_lifting.arrow_arguments signature.declaration.val_val.val_type)
    ~f:is_arrow

let signature_contract (signature : Module_inventory.signature_value) =
  let site = signature.site in
  contract_after ~scope:site.scope site.annotations ~item_loc:site.item_loc
    ~next:site.next

type prepared_callable = {
  prepared_physical_atomic : bool;
  prepared_opens : (R.Loc.t * (R.Name.t * R.Expr.t list) list) option;
  prepared_formals : R.Var.t list;
  prepared_args : R.Expr.t list;
  prepared_execution : Execution_context.boundary;
  prepared_execution_aliases : (string * Mutex_execution.witness) list;
  prepared_implicit : (string * string * Types.type_expr * R.Type.t * R.Loc.t) list;
  prepared_passed : string list;
      (** The implicit parameters that callers pass, explicit ones in an atomic contract.
      *)
  prepared_roles : (bool * bool) list;
  prepared_returns : R.Var.t list;
  prepared_returns_value : bool;
  prepared_outcome : (string * R.Type.t) option;
      (** The variable of the raised outcome and its type, for a callable that may raise.
      *)
  prepared_requires : R.Spec.t list;
  prepared_ensures : R.Spec.t list;
  prepared_logical_ensures : R.Spec.t list;
  prepared_atomic_result : R.Spec.t list;
      (** For an atomic contract, that its result is in its type's range at the
          linearization point. *)
  prepared_pre_formulas : R.Expr.t list;
  prepared_post_formulas : R.Expr.t list;
}
(** The contract declaration shared by imports and checked forwarding procedures. *)

let prepare_callable ?(validate = false) ?in_range ?raising ctx ~(at : Location.t) ~args
    ~result (contract : S.contract option) =
  let ctx = { ctx with given = { ctx.given with execution_types = result :: args } } in
  let l = loc at in
  let header = Option.bind contract ~f:(fun c -> c.header) in
  let raw = Raw_contract.of_header header in
  let passed = Callback_lifting.passed_implicits contract in
  let ctx =
    {
      ctx with
      given = { ctx.given with raw_flow = ctx.given.raw_flow || Raw_contract.any raw };
    }
  in
  let stored_result = if raw.result then Predef.type_option result else result in
  let header_names =
    match header with
    | None -> Ok ("result", List.map args ~f:(fun _ -> None))
    | Some h ->
        let* result =
          match h.hd_ret with
          | [ Lvar id ] -> Ok id.pid_str
          | [ Lwild ] | [] -> Ok "result"
          | _ -> unsupported h.hd_name.pid_loc "A contract naming several results"
        in
        let* names =
          all h.hd_args ~f:(function
            | S.Lvar id -> Ok (Some id.pid_str)
            | Lunit _ | Lwild -> Ok None
            | Lghost (id, _) ->
                unsupported id.pid_loc "A ghost parameter of a library's function")
        in
        if List.length names = List.length args then Ok (result, names)
        else
          error h.hd_name.pid_loc
            (Printf.sprintf "This contract names %d arguments, but this function has %d"
               (List.length names) (List.length args))
  in
  let open State.Syntax in
  let* () = State.of_result (Callable_contract.validate contract) in
  let* () =
    State.of_result
      (match contract with
      | Some contract when Raw_contract.any raw && (contract.pure || contract.atomic) ->
          unsupported at "Raw binders in pure or logically atomic contracts"
      | _ -> Ok ())
  in
  let* () =
    if Raw_contract.any raw && Option.is_some raising then
      State.of_result (unsupported at "Raw binders on procedures that may raise")
    else State.return ()
  in
  let* () =
    State.of_result
      (Datatypes.validate_callable_indices ctx.given.types ~at ~args ~result)
  in
  let* () =
    State.modify (fun (s : State.state) ->
        { s with names = { s.names with used = Set.add s.names.used "r" } })
  in
  let* ctx, execution = Execution_context.prepare_boundary ctx ~at contract in
  let* result_typ = State.typ ctx ~at stored_result in
  let* () =
    State.note_domain ctx.given.types
      (if raw.result then stored_result else Datatypes.result_type ctx.given.types result)
  in
  let* result_name, names = State.of_result header_names in
  let* params =
    State.all
      (List.mapi (List.zip_exn names args) ~f:(fun index argument -> (index, argument)))
      ~f:(fun (index, (n, t)) ->
        let marked = Raw_contract.argument raw index in
        let stored = if marked then Predef.type_option t else t in
        let* raven = State.fresh (Option.value n ~default:"x") in
        let* typ = State.typ ctx ~at stored in
        let+ () = State.note_domain ctx.given.types stored in
        (n, raven, t, marked, R.Var.make ~loc:l (ident ~loc:l raven) typ))
  in
  (* A function that may raise, as [raising] says, returns its outcome last. *)
  let* outcome =
    match raising with
    | None -> State.return None
    | Some set ->
        let* typ = State.typ ctx ~at outcome_type in
        let+ raised = State.fresh "raised" in
        Some (set, raised, typ)
  in
  let returns =
    (if is_unit result && not raw.result then []
     else [ R.Var.make ~loc:l (ident ~loc:l "r") result_typ ])
    @ Option.value_map outcome ~default:[] ~f:(fun (_, raised, typ) ->
        [ R.Var.make ~loc:l (ident ~loc:l raised) typ ])
  in
  let named =
    (result_name, "r", result, raw.result)
    :: List.filter_map params ~f:(fun (n, raven, t, marked, _) ->
        Option.map n ~f:(fun n -> (n, raven, t, marked)))
  in
  let* bindings =
    State.all named ~f:(fun (n, raven, _, marked) ->
        if not marked then State.return (n, Raven raven)
        else
          let carrier = R.Expr.var ~loc:l (name ~loc:l raven) in
          let value = State.raw_project ~loc:l carrier in
          let+ () = State.register_raw value carrier in
          (n, Value value))
  in
  let env =
    {
      ctx;
      var_types = List.map named ~f:(fun (n, _, t, _) -> (n, t));
      logical_definition = false;
      data = ctx.given.types;
      funcs = ctx.given.spec_funcs;
      vars = bindings;
    }
  in
  let env =
    if is_unit result && not raw.result then
      bind env result_name (Value (unit_value ~loc:l))
    else env
  in
  let env =
    Option.value_map outcome ~default:env ~f:(fun (_, raised, _) ->
        {
          (bind env outcome_name (Raven raised)) with
          var_types = (outcome_name, outcome_type) :: env.var_types;
        })
  in
  let raises = Option.value_map contract ~default:[] ~f:(fun c -> c.raises) in
  let atomic_raises =
    Option.value_map contract ~default:[] ~f:(fun c -> c.atomic_raises)
  in
  let on_return terms =
    if Option.is_some outcome then List.map terms ~f:Exceptions.on_return else terms
  in
  let requires = Option.value_map contract ~default:[] ~f:(fun c -> c.requires) in
  let atomic_requires =
    Option.value_map contract ~default:[] ~f:(fun c -> c.atomic_requires)
  in
  (* The implicit parameters the header declares with types first, in their order. *)
  let* declared =
    State.all
      (Option.value_map
         (Option.bind contract ~f:(fun c -> c.S.header))
         ~default:[]
         ~f:(fun h ->
           List.filter_map h.S.hd_implicit ~f:(fun p ->
               Option.map p.S.implicit_type ~f:(fun pty -> (p, pty)))))
      ~f:(fun ((p : S.implicit_param), pty) ->
        let at = p.implicit_name.pid_loc in
        let* t =
          State.of_result
            (Source.ocaml_type
               ~variables:(annotation_variables env.ctx.given)
               ~closed:false env.ctx.given.env ~at pty)
        in
        let* typ = State.typ env.ctx ~at t in
        let+ raven = State.fresh p.implicit_name.pid_str in
        (p.implicit_name.pid_str, raven, t, typ, loc at))
  in
  let known =
    List.fold declared ~init:env ~f:(fun env (n, raven, t, _, _) ->
        { (bind env n (Raven raven)) with var_types = (n, t) :: env.var_types })
  in
  let* inferred = free_typed known (requires @ atomic_requires) ~at in
  (* The carried value comes first, as in procedures. *)
  let carried, inferred =
    List.partition_tf inferred ~f:(fun (x, _, _, _, _) -> String.equal x S.carried_name)
  in
  let implicit = carried @ declared @ inferred in
  let roles =
    List.map implicit ~f:(fun (x, _, _, _, _) ->
        ( List.exists requires ~f:(fun term ->
              List.mem (term_names term) x ~equal:String.equal),
          List.exists atomic_requires ~f:(fun term ->
              List.mem (term_names term) x ~equal:String.equal) ))
  in
  let env =
    List.fold implicit ~init:env ~f:(fun env (n, raven, t, _, _) ->
        { (bind env n (Raven raven)) with var_types = (n, t) :: env.var_types })
  in
  let* () =
    State.of_result
    @@
    if not validate then Ok ()
    else
      let predicates q =
        Option.map
          (List.Assoc.find ctx.given.preds (logical_key env q) ~equal:String.equal)
          ~f:snd
      in
      let clauses =
        Option.value_map contract ~default:[] ~f:(fun c ->
            c.requires @ c.ensures @ c.atomic_requires @ c.atomic_ensures)
      in
      Signature_contract.terms ~expected:Predef.type_bool ~logical_types:ctx.given.types
        ~predicates ~environment:ctx.given.env ~variables:env.var_types clauses
  in
  let* logical_requires =
    State.all requires ~f:(formula (Execution_context.entry_environment env))
  in
  let clauses ?atomic terms =
    State.all terms ~f:(fun t ->
        State.map (formula env t) ~f:(fun e -> R.Spec.make ?atomic e))
  in
  let requires = List.map logical_requires ~f:R.Spec.make in
  let* atomic_requires = clauses ~atomic:true atomic_requires in
  let* logical_ensures =
    contract_postcondition_formulas ?in_range env ~at
      (on_return (Option.value_map contract ~default:[] ~f:(fun c -> c.ensures))
      @ Option.value_map outcome ~default:[] ~f:(fun (set, _, _) ->
          Exceptions.raises_postconditions ctx.given.types ~at raises set))
  in
  let* execution_ensures =
    Execution_context.exit_resources env execution ~at ~raising:(Option.is_some outcome)
      contract
  in
  let* atomic_ensures =
    contract_postconditions ?in_range env ~at ~atomic:true
      (on_return (Option.value_map contract ~default:[] ~f:(fun c -> c.atomic_ensures))
      @ Option.value_map outcome ~default:[] ~f:(fun (set, _, _) ->
          Exceptions.raises_postconditions ~only:false ctx.given.types ~at
            (List.map atomic_raises ~f:(fun (p, t) -> (p, Some t)))
            (State.Raises [])
          (* Its outcome is committed with the update: it raises none but its exceptions. *)
          @
          if List.is_empty atomic_raises then []
          else Exceptions.raises_postconditions ctx.given.types ~at [] set))
  in
  (* Implicit parameters standing for the function's values are in their types' ranges. *)
  let values = Callback_lifting.value_implicits contract in
  let value_implicits =
    List.filter implicit ~f:(fun (x, _, _, _, _) -> List.mem values x ~equal:String.equal)
  in
  let* () =
    State.iter value_implicits ~f:(fun (_, _, t, _, _) ->
        State.note_domain ctx.given.types t)
  in
  let+ opens = contract_opens env contract in
  let ensures = List.map logical_ensures ~f:R.Spec.make in
  let input_domains =
    List.filter_map params ~f:(fun (_, raven, typ, marked, _) ->
        Datatypes.admissible ~loc:l ctx.given.types
          (if marked then Predef.type_option typ else typ)
          (R.Expr.var ~loc:l (Translate_context.name ~loc:l raven)))
  in
  let implicit_domains =
    List.filter_map value_implicits ~f:(fun (_, raven, t, _, _) ->
        Datatypes.admissible ~loc:l ctx.given.types t
          (R.Expr.var ~loc:l (Translate_context.name ~loc:l raven)))
  in
  let in_range = List.map (input_domains @ implicit_domains) ~f:R.Spec.make in
  let result_domain =
    let value = R.Expr.var ~loc:l (Translate_context.name ~loc:l "r") in
    if raw.result then Datatypes.admissible ~loc:l ctx.given.types stored_result value
    else Datatypes.result_admissible ~loc:l ctx.given.types result value
  in
  let prepared_logical_ensures =
    List.map
      (Option.to_list result_domain @ logical_ensures)
      ~f:(fun post ->
        R.Spec.make
          (List.fold_right (input_domains @ logical_requires) ~init:post
             ~f:(fun pre post -> R.Expr.binary ~loc:l Impl pre post)))
  in
  let result_in_range ?atomic () =
    match outcome with
    | None -> List.map (Option.to_list result_domain) ~f:(R.Spec.make ?atomic)
    | Some (_, raised, typ) ->
        Option.to_list
          (Option.map result_domain ~f:(fun admissible ->
               R.Spec.make ?atomic
                 (R.Expr.binary ~loc:l Impl
                    (R.Expr.binary ~loc:l Eq
                       (R.Expr.var ~loc:l (name ~loc:l raised))
                       (no_exception ~loc:l typ))
                    admissible)))
  in
  {
    prepared_physical_atomic = Callable_contract.physically_atomic contract;
    prepared_opens = opens;
    prepared_formals =
      List.map params ~f:(fun (_, _, _, _, v) -> v)
      @ execution.formals
      @ List.map implicit ~f:(fun (source, raven, _, typ, _) ->
          let implicit = not (List.mem passed source ~equal:String.equal) in
          R.Var.make ~loc:l ~ghost:true ~implicit (ident ~loc:l raven) typ);
    prepared_passed = passed;
    prepared_args =
      List.map params ~f:(fun (_, raven, _, _, _) ->
          R.Expr.var ~loc:l (name ~loc:l raven));
    prepared_execution = execution;
    prepared_execution_aliases =
      (if List.is_empty execution.formals then []
       else
         Mutex_execution.entry_bindings
           ?trusted:ctx.given.proof_support.execution_context_path ctx.given.env
           ~implicit:(List.map implicit ~f:(fun (source, _, _, _, _) -> source))
           contract);
    prepared_implicit = implicit;
    prepared_roles = roles;
    prepared_returns = returns;
    prepared_returns_value = (not (is_unit result)) || raw.result;
    prepared_outcome = Option.map outcome ~f:(fun (_, raised, typ) -> (raised, typ));
    prepared_requires =
      in_range @ requires @ atomic_requires @ List.map execution.resources ~f:R.Spec.make;
    prepared_ensures =
      result_in_range () @ ensures @ atomic_ensures
      @ List.map execution_ensures ~f:R.Spec.make;
    prepared_logical_ensures;
    prepared_atomic_result =
      (if Option.exists contract ~f:(fun c -> c.S.atomic) then
         result_in_range ~atomic:true ()
       else []);
    prepared_pre_formulas = input_domains @ logical_requires @ execution.resources;
    prepared_post_formulas =
      Option.to_list result_domain @ logical_ensures @ execution_ensures;
  }

let prepared_member ?opens ~at ~name body prepared =
  let opens = Option.first_some opens prepared.prepared_opens in
  R.Callable.proc ~loc:(loc at) ~atomic:prepared.prepared_physical_atomic ?opens
    ~formals:prepared.prepared_formals ~returns:prepared.prepared_returns
    ~requires:prepared.prepared_requires ~ensures:prepared.prepared_ensures
    (ident ~loc:(loc at) name)
    body

(** A checked call with direct argument and result forwarding. *)
let forwarding_body ?actual ?(leading = []) ?targets ~at ~self ~target ~result ~atomic
    prepared =
  let open State.Syntax in
  let l = loc at in
  let var x = R.Expr.var ~loc:l (name ~loc:l x) in
  (* The update binds the implicit parameters, other than those passed. *)
  let is_passed source = List.mem prepared.prepared_passed source ~equal:String.equal in
  let* opened =
    if not atomic then State.return []
    else
      State.all
        (List.filter prepared.prepared_implicit ~f:(fun (source, _, _, _, _) ->
             not (is_passed source)))
        ~f:(fun (_, _, _, typ, _) ->
          let+ x = State.fresh "opened" in
          (R.Stmt.local ~loc:l ~ghost:true ~typ (ident ~loc:l x), var x))
  in
  let implicit_args =
    if not atomic then
      List.map prepared.prepared_implicit ~f:(fun (_, x, _, _, _) -> var x)
    else
      List.folding_map prepared.prepared_implicit ~init:(List.map opened ~f:snd)
        ~f:(fun values (source, x, _, _, _) ->
          match values with
          | value :: rest when not (is_passed source) -> (rest, value)
          | _ -> (values, var x))
  in
  let actual = Option.value actual ~default:prepared in
  let* execution_stmts, execution_args =
    if List.is_empty actual.prepared_execution.formals then State.return ([], [])
    else Execution_context.call_arguments ~at prepared.prepared_execution
  in
  let available =
    List.filter_map (List.zip_exn prepared.prepared_implicit implicit_args)
      ~f:(fun ((source, _, _, _, _), value) ->
        Option.some_if
          (not
             (List.Assoc.mem prepared.prepared_execution_aliases source
                ~equal:String.equal))
          value)
  in
  let* implicit_args, _ =
    State.fold actual.prepared_implicit ~init:([], available)
      ~f:(fun (values, available) (source, _, _, _, _) ->
        match
          ( List.Assoc.find actual.prepared_execution_aliases source ~equal:String.equal,
            execution_args,
            available )
        with
        | Some Mutex_execution.Owner, owner :: _, _ ->
            State.return (owner :: values, available)
        | Some Held, [ _; held ], _ -> State.return (held :: values, available)
        | None, _, value :: rest -> State.return (value :: values, rest)
        | _ ->
            State.of_result
              (error at "The forwarded operation has incompatible context arguments"))
  in
  let implicit_args = List.rev implicit_args in
  let call =
    R.Expr.call ~loc:l
      (qualified_name ~loc:l target)
      (prepared.prepared_args @ execution_args @ leading @ implicit_args)
  in
  let targets =
    Option.value targets
      ~default:(if prepared.prepared_returns_value then [ var "r" ] else [])
  in
  let call_statement =
    match targets with
    | [] -> R.Stmt.call ~loc:l call
    | targets -> R.Stmt.assign ~loc:l targets (R.Stmt.expr_rhs call)
  in
  if not atomic then State.return (execution_stmts @ [ call_statement ])
  else
    let+ token = State.fresh "token" in
    let bind =
      R.Stmt.local ~loc:l ~ghost:true
        ~typ:(R.Type.atomic_token ~loc:l (qualified_name ~loc:l self))
        ~init:(R.Stmt.expr_rhs (R.Expr.call ~loc:l (name ~loc:l "bindAU") []))
        (ident ~loc:l token)
    in
    let open_call = R.Expr.call ~loc:l (name ~loc:l "openAU") [ var token ] in
    let opening =
      match opened with
      | [] -> R.Stmt.call ~loc:l open_call
      | _ -> R.Stmt.assign ~loc:l (List.map opened ~f:snd) (R.Stmt.expr_rhs open_call)
    in
    let commit =
      R.Stmt.call ~loc:l
        (R.Expr.call ~loc:l (name ~loc:l "commitAU")
           [ var token; (if is_unit result then unit_value ~loc:l else var "r") ])
    in
    execution_stmts @ bind @ List.concat_map opened ~f:fst
    @ [ opening; call_statement; commit ]

let contains_atomic_token types typ =
  let rec contains seen typ =
    match Datatypes.desc types typ with
    | Tconstr (path, args, _) ->
        List.exists args ~f:(contains seen)
        || (not (List.mem seen path ~equal:Path.same))
           && Option.exists (Datatypes.find types path) ~f:(fun data ->
               Option.is_some data.atomic_procedure
               || List.exists data.ctors ~f:(fun constructor ->
                   List.exists constructor.args ~f:(contains (path :: seen))))
    | Ttuple components -> List.exists components ~f:(fun (_, t) -> contains seen t)
    | _ -> false
  in
  contains [] typ

(** The logical counterpart of an explicitly pure imported procedure. *)
let library_pure_name name = name ^ "$pure"

let validate_pure_contract ctx ~(at : Location.t) ~args (contract : S.contract) =
  let open State.Syntax in
  let* () =
    if List.is_empty args then
      State.of_result (unsupported at "A pure contract on a non-function library value")
    else State.return ()
  in
  let* () =
    if
      contract.atomic || raising_contract contract
      || not
           (List.is_empty contract.atomic_requires
           && List.is_empty contract.atomic_ensures)
    then State.of_result (unsupported at "An atomic or raising pure library function")
    else State.return ()
  in
  let* () =
    let env =
      {
        ctx;
        var_types = [];
        logical_definition = false;
        data = ctx.given.types;
        funcs = ctx.given.spec_funcs;
        vars = [];
      }
    in
    let resource_dependent term =
      List.exists (term_references [] term) ~f:(fun q ->
          String.equal (qualid_key q) "own"
          || List.Assoc.mem ctx.given.preds (logical_key env q) ~equal:String.equal
          || Option.is_some (atomic_method env q))
    in
    if List.exists (contract.requires @ contract.ensures) ~f:resource_dependent then
      State.of_result
        (unsupported at "A pure library function whose contract depends on heap resources")
    else State.return ()
  in
  State.return ()

let pure_contract_context ctx =
  {
    ctx with
    given = { ctx.given with mutex_execution = false; visibility_execution = false };
  }

let pure_result_equality ~at ~target prepared =
  let l = loc at in
  if not prepared.prepared_returns_value then []
  else
    [
      R.Spec.make
        (R.Expr.binary ~loc:l Eq
           (R.Expr.var ~loc:l (name ~loc:l "r"))
           (R.Expr.call ~loc:l (qualified_name ~loc:l target) prepared.prepared_args));
    ]

let pure_logical_member ~at ~name ?body ?(inherit_contract = false) prepared result_type =
  let l = loc at in
  R.Callable.func ~loc:l ~formals:prepared.prepared_formals
    ~returns:[ R.Var.make ~loc:l (ident ~loc:l "r") result_type ]
    ~ensures:(if inherit_contract then [] else prepared.prepared_logical_ensures)
    (ident ~loc:l name) body

let library_pure_members ctx ~(at : Location.t) ~name ~args ~result
    (contract : S.contract) =
  let open State.Syntax in
  let ctx = pure_contract_context ctx in
  let* () = validate_pure_contract ctx ~at ~args contract in
  let* prepared = prepare_callable ctx ~at ~args ~result (Some contract) in
  let* () =
    if List.is_empty prepared.prepared_implicit then State.return ()
    else State.of_result (unsupported at "A pure library function with ghost parameters")
  in
  let logical_name = library_pure_name name in
  let* result_type = State.typ ctx ~at result in
  let logical = pure_logical_member ~at ~name:logical_name prepared result_type in
  let procedure =
    prepared_member ~at ~name None
      {
        prepared with
        prepared_ensures =
          prepared.prepared_ensures
          @ pure_result_equality ~at ~target:logical_name prepared;
      }
  in
  State.return [ logical; procedure ]

(** The parameters of a callback's mask member in a callable with [prepared] contract that
    takes the closure at [position], with the callable's arguments for them: the closure's
    environment, the carried value and the executing thread, which stay fixed while the
    callable runs, unlike the locks it holds. *)
let callback_mask_parameters ?(carried = true) ~l prepared ~position =
  let closure =
    ( List.nth_exn prepared.prepared_formals position,
      List.nth_exn prepared.prepared_args position )
  in
  let carried =
    List.filter_map prepared.prepared_implicit ~f:(fun (source, raven, _, typ, _) ->
        Option.some_if
          (carried && String.equal source S.carried_name)
          ( R.Var.make ~loc:l ~ghost:true (ident ~loc:l raven) typ,
            R.Expr.var ~loc:l (name ~loc:l raven) ))
  in
  let execution =
    List.zip_exn prepared.prepared_execution.formals prepared.prepared_execution.arguments
    |> Fn.flip List.take 1
  in
  (closure :: carried) @ execution

(** An assumed library value or procedure, using the shared contract preparation;
    [callback_masks] adds what the callables of its closure modules open to its mask. *)
let library_function ?raising ?opens ?(callback_masks = []) ctx ~(at : Location.t) ~name
    ~args ~result contract =
  let open State.Syntax in
  let* () =
    State.of_result
      (Datatypes.validate_callable_indices ctx.given.types ~at ~args ~result)
  in
  match (args, contract) with
  | [], None ->
      let open State.Syntax in
      let* () =
        State.note_domain ctx.given.types (Datatypes.result_type ctx.given.types result)
      in
      let+ result_type = State.typ ctx ~at result in
      let l = loc at in
      R.Callable.func ~loc:l
        ~returns:[ R.Var.make ~loc:l (ident ~loc:l "r") result_type ]
        ~ensures:(Option.to_list (result_spec ctx ~loc:l result "r"))
        (ident ~loc:l name) None
  | [], Some _ ->
      State.of_result
        (unsupported at "A contract of a library's value other than a function")
  | _ ->
      let* prepared =
        prepare_callable ~in_range:true ?raising ctx ~at ~args ~result contract
      in
      let+ opens = State.of_result (merge_opens ~at prepared.prepared_opens opens) in
      let l = loc at in
      let opens =
        add_opens ~l opens
          (List.map callback_masks ~f:(fun (mask, position) ->
               let parameters = callback_mask_parameters ~l prepared ~position in
               (qualified_name ~loc:l mask, List.map parameters ~f:snd)))
      in
      let prepared =
        {
          prepared with
          prepared_ensures = prepared.prepared_ensures @ prepared.prepared_atomic_result;
        }
      in
      prepared_member ?opens ~at ~name None prepared

(** Stable import facts neither consume ownership nor inspect mutable state. *)
let stable_library_contract ctx ~at ~persistent ~description (contract : S.contract) =
  let* () =
    if
      contract.S.atomic || contract.pure
      || Callable_contract.physically_atomic (Some contract)
      || Option.is_some contract.opens
      || (not
            (List.is_empty contract.requires
            && List.is_empty contract.atomic_requires
            && List.is_empty contract.atomic_ensures
            && List.is_empty contract.raises
            && List.is_empty contract.atomic_raises
            && List.is_empty contract.variant))
      || Option.is_some contract.continues
    then unsupported at (description ^ " with preconditions, effects, or modifiers")
    else Ok ()
  in
  let env =
    {
      ctx;
      var_types = [];
      logical_definition = false;
      data = ctx.given.types;
      funcs = ctx.given.spec_funcs;
      vars = [];
    }
  in
  let consumable q =
    String.equal (qualid_key q) "own"
    || Option.is_some (atomic_method env q)
    || Option.exists
         (List.Assoc.find ctx.given.preds (logical_key env q) ~equal:String.equal)
         ~f:(fun (backend, _) -> not (List.mem persistent backend ~equal:String.equal))
  in
  let rec field_read (term : S.term) =
    match term.term_desc with
    | Tfield _ -> true
    | _ -> List.exists (subterms term) ~f:field_read
  in
  let* () =
    if
      List.exists contract.ensures ~f:(fun term ->
          List.exists (term_references [] term) ~f:consumable)
    then unsupported at (description ^ " granting consumable resources")
    else Ok ()
  in
  if List.exists contract.ensures ~f:field_read then
    unsupported at (description ^ " reading fields")
  else Ok ()

(** Reading a constant preserves its identity and acquires only duplicable facts. *)
let library_value_members ctx ~(at : Location.t) ~name ~result ~persistent contract =
  let open State.Syntax in
  let* constant = library_function ctx ~at ~name ~args:[] ~result None in
  match contract with
  | None -> State.return [ constant ]
  | Some contract ->
      let* () =
        State.of_result
          (stable_library_contract ctx ~at ~persistent
             ~description:"An imported value contract" contract)
      in
      let* prepared = prepare_callable ctx ~at ~args:[] ~result (Some contract) in
      let* result_type = State.typ ctx ~at result in
      let l = loc at in
      let equality =
        R.Spec.make
          (R.Expr.binary ~loc:l Eq
             (R.Expr.var ~loc:l (Translate_context.name ~loc:l "r"))
             (R.Expr.call ~loc:l (Translate_context.name ~loc:l name) []))
      in
      State.return
        [
          constant;
          R.Callable.proc ~loc:l ~kind:Lemma
            ~formals:[ R.Var.make ~loc:l (ident ~loc:l "r") result_type ]
            ~requires:[ equality ] ~ensures:prepared.prepared_ensures
            (ident ~loc:l (library_value_accessor name))
            None;
        ]

(** A local import's trusted contract describes no shared-memory transitions. *)
let library_local_members ctx ~at ~name ~args ~result ~persistent contract =
  let open State.Syntax in
  let* contract =
    State.of_result
      (Report.expect ~at "A contract for a local imported operation" contract)
  in
  let* () =
    State.of_result
      (stable_library_contract ctx ~at ~persistent
         ~description:"A local imported contract" contract)
  in
  let* prepared = prepare_callable ctx ~at ~args ~result (Some contract) in
  let* () =
    State.of_result
      (if List.is_empty prepared.prepared_implicit then Ok ()
       else unsupported at "A local imported contract with ghost parameters")
  in
  let l = loc at in
  let conjunction terms =
    List.fold_right terms ~init:(R.Expr.bool ~loc:l true) ~f:(fun term rest ->
        R.Expr.binary ~loc:l And term rest)
  in
  let predicate suffix formals formulas =
    R.Callable.func ~loc:l ~kind:Pred ~inline:true ~formals
      (ident ~loc:l (name ^ suffix))
      (Some (conjunction formulas))
  in
  State.return
    [
      prepared_member ~at ~name None prepared;
      predicate "$local_pre" prepared.prepared_formals prepared.prepared_pre_formulas;
      predicate "$local_post"
        (prepared.prepared_formals @ prepared.prepared_returns)
        prepared.prepared_post_formulas;
    ]

(** The carried type and the callbacks' environment types of [worker], as members of the
    module at [path]. *)
let carried_and_environment_types ~path (worker : Polymorphic_functions.t) =
  Datatypes.callback_type ~typ:worker.carried
    ~backend:Qualified_name.{ path; name = Polymorphic_functions.carried_type }
    ~at:worker.loc
  :: List.map worker.callbacks ~f:(fun callback ->
      Datatypes.callback_type ~typ:callback.callback_type
        ~backend:
          Qualified_name.{ path; name = Polymorphic_functions.environment_type callback }
        ~at:worker.loc)

(** What the procedure of [callback] may raise, if it may. *)
let callback_raising (callback : Polymorphic_functions.callback) =
  Option.map callback.callback_raises ~f:(function
    | `Exceptions keys -> State.Raises keys
    | `Any -> State.Raises_any)

(** The arguments of a partial application's function: the [captured] ones it supplies,
    and the callback's [explicit] ones at the positions [left_out], then after them. *)
let interleave_left_out left_out captured explicit =
  let rec go i captured explicit acc =
    match (captured, explicit) with
    | [], _ | _, [] -> List.rev_append acc (captured @ explicit)
    | c :: cs, e :: es ->
        if List.mem left_out i ~equal:Int.equal then go (i + 1) captured es (e :: acc)
        else go (i + 1) cs explicit (c :: acc)
  in
  go 0 captured explicit []

(** The name of the interface of the closure modules that [worker] takes. *)
let callback_interface_name = Polymorphic_functions.closure_interface_name

(** The procedure [name] of [callback] in a closure module, prepared in [ctx] from its
    clause, which takes the closure's environment first, with the callback's result type;
    its index types checked first if [validate]. *)
let callback_callable ?(validate = false) ctx ~at ~name
    (callback : Polymorphic_functions.callback) =
  let open State.Syntax in
  let contract = { callback.callback_contract with callbacks = [] } in
  let rec arrows (t : Types.type_expr) =
    match Types.get_desc (Datatypes.expand ctx.given.types t) with
    | Tarrow (_, a, r, _) ->
        let args, result = arrows r in
        (a :: args, result)
    | _ -> ([], t)
  in
  let args, result = arrows callback.callback_type in
  let header =
    Option.map contract.header ~f:(fun h ->
        let hd_ret = match h.S.hd_ret with [ S.Lunit _ ] -> [ S.Lwild ] | ret -> ret in
        {
          S.hd_name = { h.hd_name with pid_str = name };
          hd_ret;
          hd_args = S.Lvar h.hd_name :: h.hd_args;
          hd_implicit = h.hd_implicit;
          hd_arg_types = h.hd_arg_types;
          hd_ret_type = h.hd_ret_type;
        })
  in
  let args = callback.callback_type :: args in
  let* () =
    if validate then
      State.of_result
        (Datatypes.validate_callable_indices ctx.given.types ~at ~args ~result)
    else State.return ()
  in
  let+ prepared =
    prepare_callable ?raising:(callback_raising callback) ctx ~at ~args ~result
      (Some { contract with header })
  in
  (prepared, result)

(** The interface of the closure modules of [worker], whose function has [contract],
    translated in [given], the context of its procedure: the value dictionaries of its
    type variables, its callbacks' environment types, the contract's given predicates, and
    each callback's procedure, which takes the closure's environment first. A callback
    with nested callbacks is instead a functor member over the closure module of their
    arguments, whose interface comes first among the interfaces, by worker, that this
    returns. *)
let rec callback_interface ~(given : inputs) ~(contract : S.contract option)
    (worker : Polymorphic_functions.t) =
  let open State.Syntax in
  let l = loc worker.loc in
  let interface = callback_interface_name worker in
  let path = String.split interface ~on:'.' in
  let local member = String.concat ~sep:"." (path @ [ member ]) in
  let parameter index = "A" ^ Int.to_string index in
  let types =
    List.mapi worker.scheme.variables ~f:(fun index variable ->
        Datatypes.variable_type ~variable ~owner:path ~parameter:(parameter index)
          ~at:worker.loc)
    @ carried_and_environment_types ~path worker
    @ given.types
  in
  let closure = worker.name ^ ".C" in
  let preds =
    List.map given.preds ~f:(fun (key, (backend, parameters)) ->
        match String.chop_prefix backend ~prefix:(closure ^ ".") with
        | Some member -> (key, (local member, parameters))
        | None -> (key, (backend, parameters)))
  in
  let given =
    { given with types; preds; primitive_namespace = path; current_polymorphic = None }
  in
  let ctx = { given; au = None } in
  let dictionaries =
    List.mapi worker.scheme.variables ~f:(fun index _ ->
        R.Member.instance ~loc:l
          (ident ~loc:l (parameter index))
          (qualified_name ~loc:l Prelude.value_interface))
  in
  let environments =
    R.Member.type_ ~loc:l ~rep:false
      (ident ~loc:l Polymorphic_functions.carried_type)
      None
    :: List.map worker.callbacks ~f:(fun callback ->
        R.Member.type_ ~loc:l ~rep:false
          (ident ~loc:l (Polymorphic_functions.environment_type callback))
          None)
  in
  let* predicates =
    State.all
      (Option.value_map contract ~default:[] ~f:(fun c -> c.S.given))
      ~f:(fun (declaration : S.given) ->
        let key = declaration.given_name.pid_str in
        let _, parameter_types = List.Assoc.find_exn preds key ~equal:String.equal in
        let+ formals =
          State.all
            (List.mapi parameter_types ~f:(fun i t -> (i, t)))
            ~f:(fun (i, t) ->
              let+ typ = State.typ ctx ~at:declaration.given_loc t in
              R.Var.make ~loc:l (ident ~loc:l ("p" ^ Int.to_string i)) typ)
        in
        R.Member.callable
          (R.Callable.func ~loc:l ~kind:Pred ~formals
             (ident ~loc:l ("given_" ^ key))
             None))
  in
  let* procedures =
    State.all worker.callbacks ~f:(fun callback ->
        let nested = Polymorphic_functions.nested_worker worker callback in
        let* inner =
          match nested with
          | None -> State.return []
          | Some nested -> callback_interface ~given ~contract:None nested
        in
        (* The arguments' closure module is the parameter of the member's signature. *)
        let signature = local (Polymorphic_functions.nested_signature callback) in
        let argument_closure =
          String.split signature ~on:'.' @ [ Polymorphic_functions.closure_parameter ]
        in
        let ctx =
          match nested with
          | None -> ctx
          | Some nested ->
              let types =
                carried_and_environment_types ~path:argument_closure nested
                @ ctx.given.types
              in
              { ctx with given = { ctx.given with types } }
        in
        let contract = { callback.callback_contract with callbacks = [] } in
        let at =
          Option.value_map contract.header ~default:worker.loc ~f:(fun h ->
              h.S.hd_name.pid_loc)
        in
        let name = "call_" ^ callback.callback_name in
        let* prepared, _ = callback_callable ~validate:true ctx ~at ~name callback in
        let l = loc at in
        let implicit_value x =
          List.find_map prepared.prepared_implicit ~f:(fun (source, raven, _, typ, _) ->
              Option.some_if (String.equal source x)
                ( R.Expr.var ~loc:l (Translate_context.name ~loc:l raven),
                  R.Var.make ~loc:l (ident ~loc:l raven) typ ))
        in
        (* A tied implicit parameter is related to the closure's environment, which the
           procedure requires; one of a nested callback is too, at the environment it is
           passed. *)
        let tied (c : Polymorphic_functions.callback) =
          List.filter_map (Callback_lifting.tied_implicits c.callback_contract)
            ~f:(fun (x, _) -> Option.map (implicit_value x) ~f:(fun value -> (x, value)))
        in
        let ties_declared =
          List.map (tied callback) ~f:(fun (x, (_, formal)) ->
              R.Member.callable
                (R.Callable.func ~loc:l
                   ~formals:[ List.hd_exn prepared.prepared_formals; formal ]
                   ~returns:[ R.Var.make ~loc:l (ident ~loc:l "r") (R.Type.bool ~loc:l) ]
                   (ident ~loc:l (Polymorphic_functions.tie_member callback x))
                   None))
        in
        let ties =
          List.map (tied callback) ~f:(fun (x, (value, _)) ->
              tie ~loc:l
                ~member:(local (Polymorphic_functions.tie_member callback x))
                (List.hd_exn prepared.prepared_args)
                value)
          @ List.concat_map (Option.to_list nested) ~f:(fun nested ->
              List.concat_map nested.callbacks ~f:(fun inner ->
                  List.map (tied inner) ~f:(fun (x, (value, _)) ->
                      tie ~loc:l
                        ~member:
                          (String.concat ~sep:"."
                             (argument_closure
                             @ [ Polymorphic_functions.tie_member inner x ]))
                        (List.nth_exn prepared.prepared_args (inner.callback_position + 1))
                        value)))
        in
        let prepared =
          { prepared with prepared_requires = prepared.prepared_requires @ ties }
        in
        (* Unless the contract bounds what the procedure opens, each closure module's mask
           member does, which defaults to what its procedure needs. *)
        let member = Polymorphic_functions.mask_member callback in
        let parameters = callback_mask_parameters ~l prepared ~position:0 in
        let mask, opens =
          match prepared.prepared_opens with
          | Some _ -> ([], None)
          | None ->
              ( [
                  R.Member.mask ~loc:l ~formals:(List.map parameters ~f:fst)
                    (ident ~loc:l member) None;
                ],
                Some
                  ( l,
                    [ (qualified_name ~loc:l (local member), List.map parameters ~f:snd) ]
                  ) )
        in
        let nested_opens =
          List.concat_map (Option.to_list nested) ~f:(fun nested ->
              List.map nested.callbacks ~f:(fun inner ->
                  ( qualified_name ~loc:l
                      (String.concat ~sep:"."
                         (argument_closure @ [ Polymorphic_functions.mask_member inner ])),
                    List.map ~f:snd
                      (callback_mask_parameters ~carried:false ~l prepared
                         ~position:(inner.callback_position + 1)) )))
        in
        let opens =
          add_opens ~l (Option.first_some opens prepared.prepared_opens) nested_opens
        in
        let procedure =
          R.Member.callable (prepared_member ?opens ~at ~name None prepared)
        in
        let members =
          match nested with
          | None -> [ procedure ]
          | Some nested ->
              let params =
                [
                  ( ident ~loc:l Polymorphic_functions.closure_parameter,
                    qualified_name ~loc:l (callback_interface_name nested) );
                ]
              in
              [
                R.Member.module_ ~loc:l ~interface:true ~params
                  (ident ~loc:l (Polymorphic_functions.nested_signature callback))
                  [ procedure ];
                R.Member.functor_member ~loc:l ~params
                  (ident ~loc:l (Polymorphic_functions.nested_member callback))
                  ( qualified_name ~loc:l signature,
                    [
                      R.Type.named ~loc:l
                        (qualified_name ~loc:l Polymorphic_functions.closure_parameter)
                        [];
                    ] );
              ]
        in
        State.return (inner, mask @ ties_declared @ members))
  in
  (* The interface module, with the support its namespace needs, is made at emission. *)
  State.return
    (List.concat_map procedures ~f:fst
    @ [
        ( worker.name,
          dictionaries @ environments @ predicates @ List.concat_map procedures ~f:snd );
      ])

(** The relations of a closure module between its environment and the tied implicit
    parameters of its [callback], whose procedure is prepared as [prepared]: the relation
    of [x], the [i]th of them, is [relation i x environment value] if that is [Some _],
    and otherwise holds of every value. *)
let tie_definitions ~at prepared (callback : Polymorphic_functions.callback) ~relation =
  let l = loc at in
  List.filter_mapi (Callback_lifting.tied_implicits callback.callback_contract)
    ~f:(fun i (x, _) ->
      List.find_map prepared.prepared_implicit ~f:(fun (source, raven, _, typ, _) ->
          Option.some_if (String.equal source x) (raven, typ))
      |> Option.map ~f:(fun (raven, typ) ->
          let value = R.Expr.var ~loc:l (Translate_context.name ~loc:l raven) in
          let body =
            Option.value
              (relation i x (List.hd_exn prepared.prepared_args) value)
              ~default:(R.Expr.bool ~loc:l true)
          in
          R.Member.callable
            (R.Callable.func ~loc:l
               ~formals:
                 [
                   List.hd_exn prepared.prepared_formals;
                   R.Var.make ~loc:l (ident ~loc:l raven) typ;
                 ]
               ~returns:[ R.Var.make ~loc:l (ident ~loc:l "r") (R.Type.bool ~loc:l) ]
               (ident ~loc:l (Polymorphic_functions.tie_member callback x))
               (Some body))))

(** The members of the module at [path] that implements the interface of [into]'s closure
    modules by forwarding to the module at [source], which implements [from]'s: its types
    are [source]'s, and each callback's procedure calls [source]'s, which [into] takes
    [offset] values before. A callback with nested callbacks is a functor member, whose
    parameter an adapter the other way makes an argument of [source]'s functor member. *)
let rec adapter_members ~(given : inputs) ~at ~path ~source ~offset
    ~(into : Polymorphic_functions.t) ~(from : Polymorphic_functions.t) =
  let open State.Syntax in
  let l = loc at in
  let member path x = String.concat ~sep:"." (path @ [ x ]) in
  let by_position callbacks =
    List.sort callbacks ~compare:(fun a b ->
        Int.compare a.Polymorphic_functions.callback_position b.callback_position)
  in
  let pairs =
    match List.zip (by_position into.callbacks) (by_position from.callbacks) with
    | Ok pairs
      when List.for_all pairs ~f:(fun (t, n) ->
               t.Polymorphic_functions.callback_position = n.callback_position + offset)
           && List.is_empty into.given_predicates
           && not into.carries ->
        Some pairs
    | _ -> None
  in
  let* pairs =
    State.of_result
      (Report.expect ~at
         "A function whose callbacks are those of the nested callbacks it is passed for"
         pairs)
  in
  let type_member name definition =
    R.Member.type_ ~loc:l ~rep:false (ident ~loc:l name)
      (Some (R.Type.named ~loc:l (qualified_name ~loc:l definition) []))
  in
  let types =
    type_member Polymorphic_functions.carried_type
      (member source Polymorphic_functions.carried_type)
    :: List.map pairs ~f:(fun (t, n) ->
        type_member
          (Polymorphic_functions.environment_type t)
          (member source (Polymorphic_functions.environment_type n)))
  in
  let ctx =
    {
      given =
        { given with types = carried_and_environment_types ~path into @ given.types };
      au = None;
    }
  in
  (* The procedure [name] of [t] in [ctx], which calls [target]. *)
  let forwarding ctx (t : Polymorphic_functions.callback)
      (n : Polymorphic_functions.callback) ~name ~target =
    let* prepared, result = callback_callable ctx ~at ~name t in
    (* [t]'s tied implicit parameters are [n]'s, in order, which may stand for values
       that their types admit. *)
    let outer =
      tie_definitions ~at prepared t ~relation:(fun i x environment value ->
          List.nth (Callback_lifting.tied_implicits n.callback_contract) i
          |> Option.map ~f:(fun (y, _) ->
              let tie =
                R.Expr.call ~loc:l
                  (qualified_name ~loc:l
                     (member source (Polymorphic_functions.tie_member n y)))
                  [ environment; value ]
              in
              let admitted =
                if
                  List.mem
                    (Callback_lifting.value_implicits (Some n.callback_contract))
                    y ~equal:String.equal
                then
                  List.find_map prepared.prepared_implicit
                    ~f:(fun (source, _, typ, _, _) ->
                      Option.some_if (String.equal source x) typ)
                  |> Option.bind ~f:(fun typ ->
                      Datatypes.admissible ~loc:l ctx.given.types typ value)
                else None
              in
              Option.value_map admitted ~default:tie ~f:(fun admitted ->
                  R.Expr.binary ~loc:l And tie admitted)))
    in
    let var x = R.Expr.var ~loc:l (Translate_context.name ~loc:l x) in
    let targets =
      (if prepared.prepared_returns_value then [ var "r" ] else [])
      @ Option.value_map prepared.prepared_outcome ~default:[] ~f:(fun (raised, _) ->
          [ var raised ])
    in
    let+ body =
      forwarding_body ~targets ~at ~self:name ~target ~result
        ~atomic:(S.is_atomic t.callback_contract)
        prepared
    in
    ( outer,
      R.Member.callable
        (R.Callable.proc ~loc:l ~formals:prepared.prepared_formals
           ~returns:prepared.prepared_returns (ident ~loc:l name) (Some body)) )
  in
  let* procedures =
    State.all pairs ~f:(fun (t, n) ->
        let name = "call_" ^ t.callback_name in
        let target = "call_" ^ n.callback_name in
        match
          ( Polymorphic_functions.nested_worker into t,
            Polymorphic_functions.nested_worker from n )
        with
        | None, None ->
            let+ outer, procedure =
              forwarding ctx t n ~name ~target:(member source target)
            in
            outer @ [ procedure ]
        | Some into_nested, Some from_nested ->
            let functor_path = path @ [ Polymorphic_functions.nested_member t ] in
            let parameter = functor_path @ [ Polymorphic_functions.closure_parameter ] in
            let adapter = functor_path @ [ "Adapter" ] in
            let* inner =
              adapter_members ~given ~at ~path:adapter ~source:parameter ~offset:0
                ~into:from_nested ~from:into_nested
            in
            let ctx =
              {
                ctx with
                given =
                  {
                    ctx.given with
                    types =
                      carried_and_environment_types ~path:parameter into_nested
                      @ ctx.given.types;
                  };
              }
            in
            let+ outer, procedure =
              forwarding ctx t n ~name
                ~target:(member (functor_path @ [ "Instance" ]) target)
            in
            let source_functor = member source (Polymorphic_functions.nested_member n) in
            outer
            @ [
                R.Member.module_ ~loc:l
                  ~params:
                    [
                      ( ident ~loc:l Polymorphic_functions.closure_parameter,
                        qualified_name ~loc:l
                          (Polymorphic_functions.interface_at
                             ~base:(String.concat ~sep:"." path) into_nested) );
                    ]
                  ~implements:
                    [
                      ( qualified_name ~loc:l (Polymorphic_functions.nested_signature t),
                        [
                          R.Type.named ~loc:l
                            (qualified_name ~loc:l Polymorphic_functions.closure_parameter)
                            [];
                        ] );
                    ]
                  (ident ~loc:l (Polymorphic_functions.nested_member t))
                  [
                    R.Member.module_ ~loc:l
                      ~implements:
                        [
                          ( qualified_name ~loc:l
                              (Polymorphic_functions.interface_at
                                 ~base:(String.concat ~sep:"." source)
                                 from_nested),
                            [] );
                        ]
                      (ident ~loc:l "Adapter") inner;
                    R.Member.instance ~loc:l
                      ~def:
                        ( qualified_name ~loc:l source_functor,
                          [
                            R.Type.named ~loc:l
                              (qualified_name ~loc:l (String.concat ~sep:"." adapter))
                              [];
                          ] )
                      (ident ~loc:l "Instance")
                      (qualified_name ~loc:l source_functor);
                    procedure;
                  ];
              ]
        | _ ->
            State.of_result
              (Report.expect ~at
                 "A callback whose nested callbacks are those of the one it is passed for"
                 None))
  in
  State.return (types @ List.concat procedures)

(** In the functor member at [functor_path] of a closure module, which a callback with
    nested callbacks is, the instance of the passed function's worker [target] at an
    adapter of the member's parameter, the closure module of [nested]'s callbacks, to
    [target]'s interface. The target takes [offset] captured values first. *)
let nested_adapter ~(given : inputs) ~at ~functor_path ~offset ~dictionaries
    (nested : Polymorphic_functions.t) (target : Polymorphic_functions.t) =
  let open State.Syntax in
  let l = loc at in
  let adapter = functor_path @ [ "Adapter" ] in
  let+ members =
    adapter_members ~given ~at ~path:adapter
      ~source:(functor_path @ [ Polymorphic_functions.closure_parameter ])
      ~offset ~into:target ~from:nested
  in
  (* [target]'s value dictionaries are those of its type variables at the call. *)
  let dictionaries =
    List.mapi dictionaries ~f:(fun index dictionary ->
        R.Member.alias ~loc:l
          ~typ:(qualified_name ~loc:l Prelude.value_interface)
          (ident ~loc:l ("A" ^ Int.to_string index))
          (qualified_name ~loc:l dictionary))
  in
  [
    R.Member.module_ ~loc:l
      ~implements:[ (qualified_name ~loc:l (callback_interface_name target), []) ]
      (ident ~loc:l "Adapter") (dictionaries @ members);
    R.Member.instance ~loc:l
      ~def:
        ( qualified_name ~loc:l target.name,
          [
            R.Type.named ~loc:l
              (qualified_name ~loc:l (String.concat ~sep:"." adapter))
              [];
          ] )
      (ident ~loc:l "Instance")
      (qualified_name ~loc:l target.name);
  ]

(** The closure module of [request], translated in [given], the context of the call's
    procedure: the worker's value dictionaries at the call, the environment types of the
    lambdas' captured variables, the choices of the given predicates as inline predicates
    over the environments, and each callback's procedure, which calls the lifted lambda
    and inherits the interface's contract. *)
let closure_module ~(given : inputs) (request : closure_request) =
  let open State.Syntax in
  let at = request.closure_loc in
  (* The callbacks' contracts have the types this closure's call gives the variables only
     the function's contract names, as the generic predicates they apply need them. The
     caller's variables are named by identity, which the function's names cannot capture. *)
  let worker, request =
    let worker = request.closure_worker in
    let bindings =
      List.filter_map (List.zip_exn worker.scheme.variables request.closure_arguments)
        ~f:(fun (variable, argument) ->
          List.find_map (Polymorphic_functions.contract_only worker) ~f:(fun (name, v) ->
              Option.some_if
                (Polymorphic_functions.same_variable v variable)
                (name, Callback_lifting.pty_of_type ~identity:true ~at argument)))
    in
    if List.is_empty bindings then (worker, request)
    else
      let instance (c : Polymorphic_functions.callback) =
        {
          c with
          callback_contract =
            Callback_lifting.map_contract_types
              ~pty:(Callback_lifting.substitute_type bindings)
              c.callback_contract;
        }
      in
      let worker = { worker with callbacks = List.map worker.callbacks ~f:instance } in
      ( worker,
        {
          request with
          closure_worker = worker;
          closure_lambdas =
            List.map request.closure_lambdas ~f:(fun lambda ->
                { lambda with lambda_callback = instance lambda.lambda_callback });
        } )
  in
  let l = loc at in
  let path = request.closure_namespace @ [ request.closure_name ] in
  let local member = String.concat ~sep:"." (path @ [ member ]) in
  let parameter index = "A" ^ Int.to_string index in
  let ctx = { given; au = None } in
  (* The components of a tuple [value] of [count] values; one value is no tuple. *)
  let components count value =
    match count with
    | 0 -> []
    | 1 -> [ value ]
    | count -> List.init count ~f:(fun i -> R.Expr.tuple_get ~loc:l value i)
  in
  (* The captured values in a closure's environment [value]. *)
  let captured_values lambda value =
    components (List.length lambda.lambda_captured) value
  in
  (* The carried names with their values in the carried value [value]. *)
  let carried_values value =
    List.zip_exn
      (List.map request.closure_carried ~f:fst)
      (components (List.length request.closure_carried) value)
  in
  let tuple_type types =
    let+ types = State.all types ~f:(fun typ -> State.typ ctx ~at typ) in
    match types with [ typ ] -> typ | types -> R.Type.tuple ~loc:l types
  in
  let* environments =
    State.all request.closure_lambdas ~f:(fun lambda ->
        let+ typ = tuple_type (List.map lambda.lambda_captured ~f:snd) in
        (lambda, typ))
  in
  let* carried_type = tuple_type (List.map request.closure_carried ~f:snd) in
  let dictionaries =
    List.mapi request.closure_dictionaries ~f:(fun index dictionary ->
        R.Member.alias ~loc:l
          ~typ:(qualified_name ~loc:l Prelude.value_interface)
          (ident ~loc:l (parameter index))
          (qualified_name ~loc:l dictionary))
  in
  let environment_types =
    R.Member.type_ ~loc:l ~rep:false
      (ident ~loc:l Polymorphic_functions.carried_type)
      (Some carried_type)
    :: List.map environments ~f:(fun (lambda, typ) ->
        R.Member.type_ ~loc:l ~rep:false
          (ident ~loc:l (Polymorphic_functions.environment_type lambda.lambda_callback))
          (Some typ))
  in
  (* The worker's types as the closure's members name them. *)
  let local_types =
    List.mapi worker.scheme.variables ~f:(fun index variable ->
        Datatypes.variable_type ~variable ~owner:path ~parameter:(parameter index)
          ~at:worker.loc)
    @ carried_and_environment_types ~path worker
    @ given.types
  in
  let local_ctx = { given = { given with types = local_types }; au = None } in
  let named =
    List.map worker.scheme.variables ~f:(fun typ ->
        (Polymorphic_functions.variable_name typ, typ))
  in
  let instantiate typ =
    Option.value
      (Option.map
         (Datatypes.substitution worker.scheme.variables request.closure_arguments)
         ~f:(fun substitute -> substitute typ))
      ~default:typ
  in
  let* predicates =
    State.all worker.given_predicates ~f:(fun (declaration : S.given) ->
        let key = declaration.given_name.pid_str in
        let* choice =
          State.of_result
            (match
               List.find request.closure_choices.choices ~f:(fun c ->
                   String.equal c.S.choice_name.pid_str key)
             with
            | Some choice -> Ok choice
            | None ->
                error at
                  (Printf.sprintf "This call needs a choice of %s, as given %s ... = t"
                     key key))
        in
        let* parameter_types =
          State.of_result
            (all declaration.given_params ~f:(fun (_, pty) ->
                 Source.ocaml_type ~variables:named ~closed:false given.env
                   ~at:declaration.given_loc pty))
        in
        let* environment_formals =
          State.all environments ~f:(fun (lambda, _) ->
              let+ raven = State.fresh lambda.lambda_callback.callback_name in
              (lambda, raven))
        in
        let* formals =
          State.all (List.zip_exn choice.choice_params parameter_types) ~f:(fun (p, t) ->
              let+ raven = State.fresh "p" in
              (p, raven, t))
        in
        let env =
          {
            ctx;
            var_types = [];
            logical_definition = false;
            data = ctx.given.types;
            funcs = ctx.given.spec_funcs;
            vars = [];
          }
        in
        let* carried_formal = State.fresh "carried" in
        (* The executing thread, where the program tracks it, is [Ghost.self] in the choice. *)
        let* execution_formal = State.fresh "execution" in
        let env =
          if not (execution_enabled ctx.given) then env
          else
            let owner = R.Expr.var ~loc:l (name ~loc:l execution_formal) in
            {
              env with
              ctx =
                {
                  env.ctx with
                  given = { env.ctx.given with execution_owner = Some owner };
                };
            }
        in
        let bind_value env ((x, typ), value) =
          { (bind env x (Value value)) with var_types = (x, typ) :: env.var_types }
        in
        let env =
          List.fold environment_formals ~init:env ~f:(fun env (lambda, raven) ->
              List.fold
                (List.zip_exn
                   (List.map lambda.lambda_captured ~f:(fun (id, typ) ->
                        (Ident.name id, typ)))
                   (captured_values lambda (R.Expr.var ~loc:l (name ~loc:l raven))))
                ~init:env ~f:bind_value)
        in
        let env =
          List.fold
            (List.zip_exn request.closure_carried
               (List.map ~f:snd
                  (carried_values (R.Expr.var ~loc:l (name ~loc:l carried_formal)))))
            ~init:env ~f:bind_value
        in
        let env =
          List.fold formals ~init:env ~f:(fun env (p, raven, t) ->
              match p.S.pat_desc with
              | Pid x ->
                  {
                    (bind env x.pid_str (Raven raven)) with
                    var_types = (x.pid_str, instantiate t) :: env.var_types;
                  }
              | _ -> env)
        in
        let* body = Spec_terms.formula env choice.choice_body in
        (* Closures capturing the same caller variable hold the same value, which the
           choice states, so that each callback learns the others' copies. *)
        let captured (lambda, raven) =
          List.zip_exn
            (List.map lambda.lambda_captured ~f:fst)
            (captured_values lambda (R.Expr.var ~loc:l (name ~loc:l raven)))
        in
        let rec agreements = function
          | [] -> []
          | first :: rest ->
              List.concat_map rest ~f:(fun other ->
                  List.filter_map (captured first) ~f:(fun (id, value) ->
                      List.find (captured other) ~f:(fun (id', _) -> Ident.same id id')
                      |> Option.map ~f:(fun (_, value') ->
                          R.Expr.binary ~loc:l Eq value value')))
              @ agreements rest
        in
        let body =
          List.fold (agreements environment_formals) ~init:body ~f:(fun body agreement ->
              R.Expr.binary ~loc:l And body agreement)
        in
        let* environment_vars =
          State.all environment_formals ~f:(fun (lambda, raven) ->
              State.return
                (R.Var.make ~loc:l (ident ~loc:l raven)
                   (R.Type.named ~loc:l
                      (qualified_name ~loc:l
                         (local
                            (Polymorphic_functions.environment_type lambda.lambda_callback)))
                      [])))
        in
        let* parameter_vars =
          State.all formals ~f:(fun (_, raven, t) ->
              let+ typ = State.typ local_ctx ~at t in
              R.Var.make ~loc:l (ident ~loc:l raven) typ)
        in
        let carried_var =
          R.Var.make ~loc:l (ident ~loc:l carried_formal)
            (R.Type.named ~loc:l
               (qualified_name ~loc:l (local Polymorphic_functions.carried_type))
               [])
        in
        let* execution_type = State.of_result (Source.ghost_type given.env ~at) in
        let* execution_typ = State.typ local_ctx ~at execution_type in
        let execution_var =
          R.Var.make ~loc:l (ident ~loc:l execution_formal) execution_typ
        in
        State.return
          (R.Member.callable
             (R.Callable.func ~loc:l ~kind:Pred ~inline:true
                ~formals:
                  (environment_vars @ [ carried_var; execution_var ] @ parameter_vars)
                (ident ~loc:l ("given_" ^ key))
                (Some body))))
  in
  let* procedures =
    State.all request.closure_lambdas ~f:(fun lambda ->
        let callback = lambda.lambda_callback in
        let contract = { callback.callback_contract with callbacks = [] } in
        (* A callback with nested callbacks is a functor member over the closure module of
           their arguments, which the passed function's worker takes through an adapter. *)
        let nested = Polymorphic_functions.nested_worker worker callback in
        let functor_path = path @ [ Polymorphic_functions.nested_member callback ] in
        let* nested_members =
          match (nested, lambda.lambda_worker) with
          | None, _ -> State.return None
          | Some nested, target ->
              let* target =
                State.of_result
                  (Report.expect ~at
                     "The worker of a function passed for a callback with nested \
                      callbacks"
                     target)
              in
              let+ members =
                nested_adapter ~given:local_ctx.given ~at ~functor_path
                  ~offset:(List.length lambda.lambda_captured)
                  ~dictionaries:lambda.lambda_dictionaries nested target
              in
              Some (nested, members)
        in
        let local_ctx =
          match nested_members with
          | None -> local_ctx
          | Some (nested, _) ->
              let types =
                carried_and_environment_types
                  ~path:(functor_path @ [ Polymorphic_functions.closure_parameter ])
                  nested
                @ local_ctx.given.types
              in
              { local_ctx with given = { local_ctx.given with types } }
        in
        (* The passed function's procedure, in the functor member its worker's instance. *)
        let procedure =
          match nested_members with
          | None -> lambda.lambda_target
          | Some _ ->
              String.concat ~sep:"."
                (functor_path
                @ [ "Instance"; (Qualified_name.of_string lambda.lambda_procedure).name ]
                )
        in
        let name = "call_" ^ callback.callback_name in
        let* declared =
          State.of_result
            (all worker.given_predicates ~f:(fun (declaration : S.given) ->
                 Result.map
                   (all declaration.given_params ~f:(fun (_, pty) ->
                        Source.ocaml_type ~variables:named ~closed:false given.env
                          ~at:declaration.given_loc pty))
                   ~f:(fun parameters -> (declaration, parameters))))
        in
        let* execution =
          State.of_result (Procedures.execution_environment local_ctx.given ~at)
        in
        let preds =
          List.map declared ~f:(fun ((declaration : S.given), parameters) ->
              ( declaration.given_name.pid_str,
                ( local ("given_" ^ declaration.given_name.pid_str),
                  List.map worker.callbacks ~f:(fun c -> c.callback_type)
                  @ [ worker.carried ] @ execution @ parameters ) ))
          @ local_ctx.given.preds
        in
        let local_ctx = { local_ctx with given = { local_ctx.given with preds } } in
        let* prepared, result = callback_callable local_ctx ~at ~name callback in
        (* A tied implicit parameter is the value of the variable the closure captures,
           if any, and otherwise unconstrained. *)
        let* (s : State.state) = State.get in
        let outer =
          tie_definitions ~at prepared callback ~relation:(fun _ x environment value ->
              List.find_map
                (List.zip_exn lambda.lambda_captured (captured_values lambda environment))
                ~f:(fun ((id, _), captured) ->
                  Option.some_if
                    (String.equal (Ident.name id) x)
                    (R.Expr.binary ~loc:l Eq captured value)))
        in
        (* The procedure's outcome is the lifted lambda's, or the named function's, if
           that may raise, or else no exception. *)
        let var x = R.Expr.var ~loc:l (Translate_context.name ~loc:l x) in
        (* A lambda whose result is unit returns no value, where the interface's procedure
           returns its generic result. *)
        let target_returns_value =
          Option.value_map
            (List.Assoc.find given.procedure_signatures lambda.lambda_procedure
               ~equal:String.equal) ~default:lambda.lambda_returns_value
            ~f:(fun signature -> signature.procedure_returns_value)
        in
        let returned =
          if prepared.prepared_returns_value && target_returns_value then [ var "r" ]
          else []
        in
        let unit_result =
          if prepared.prepared_returns_value && not target_returns_value then
            [ R.Stmt.assign ~loc:l [ var "r" ] (R.Stmt.expr_rhs (unit_value ~loc:l)) ]
          else []
        in
        let target_raises =
          match
            List.Assoc.find given.raising lambda.lambda_procedure ~equal:String.equal
          with
          | None | Some (State.Raises []) -> false
          | Some (Raises (_ :: _) | Raises_any) -> true
        in
        let targets, outcome =
          match prepared.prepared_outcome with
          | None -> (returned, unit_result)
          | Some (raised, _) when target_raises -> (returned @ [ var raised ], unit_result)
          | Some (raised, typ) ->
              ( returned,
                unit_result
                @ [
                    R.Stmt.assign ~loc:l
                      [ var raised ]
                      (R.Stmt.expr_rhs (no_exception ~loc:l typ));
                  ] )
        in
        (* The lifted lambda, or the partially applied function, takes the environment's
           components first, and the lifted lambda the carried names it uses before its
           implicit arguments, in place of the carried value. *)
        let is_carried (source, _, _, _, _) = String.equal source S.carried_name in
        (* Other callbacks' environments, which given predicates take, are not the lifted
           lambda's: its contract has them dropped. *)
        let is_environment (source, _, _, _, _) =
          List.exists worker.callbacks ~f:(fun c ->
              String.equal source c.Polymorphic_functions.callback_name)
        in
        let carried =
          match List.find prepared.prepared_implicit ~f:is_carried with
          | None -> []
          | Some (_, raven, _, _, _) ->
              let values =
                carried_values (R.Expr.var ~loc:l (Translate_context.name ~loc:l raven))
              in
              List.map lambda.lambda_carried ~f:(fun x ->
                  List.Assoc.find_exn values x ~equal:String.equal)
        in
        (* A lambda that captures the value of a tied implicit parameter does not take it
           as well. *)
        let taken (source, _, _, _, _) =
          (not
             (List.exists (Callback_lifting.tied_implicits callback.callback_contract)
                ~f:(fun (x, _) -> String.equal x source)))
          || Option.value_map
               (List.Assoc.find s.tables.procedure_implicits lambda.lambda_procedure
                  ~equal:String.equal) ~default:true ~f:(fun names ->
                 List.mem names source ~equal:String.equal)
        in
        let forwarded =
          match prepared.prepared_args with
          | closure :: explicit ->
              {
                prepared with
                prepared_args =
                  interleave_left_out lambda.lambda_left_out
                    (captured_values lambda closure)
                    explicit;
                prepared_implicit =
                  List.filter prepared.prepared_implicit ~f:(fun p ->
                      (not (is_carried p || is_environment p)) && taken p);
              }
          | [] -> prepared
        in
        let+ body =
          if not lambda.lambda_forwarded then
            (* The lifted lambda takes the carried names as its first implicit ones. *)
            let+ body =
              forwarding_body ~leading:carried ~targets ~at ~self:name ~target:procedure
                ~result ~atomic:(S.is_atomic contract) forwarded
            in
            body @ outcome
          else
            (* A named function, or a partial application with its supplied argument
               first, infers its own implicit arguments, but for those its callbacks tie
               where it is passed for a callback with nested callbacks: they are the
               nested callbacks' tied values, in order. *)
            let tied_values =
              match (nested_members, lambda.lambda_worker) with
              | Some (nested, _), Some target ->
                  let by_position callbacks =
                    List.sort callbacks ~compare:(fun a b ->
                        Int.compare a.Polymorphic_functions.callback_position
                          b.callback_position)
                  in
                  let names (c : Polymorphic_functions.callback) =
                    List.map (Callback_lifting.tied_implicits c.callback_contract) ~f:fst
                  in
                  let pairs =
                    match
                      List.zip
                        (by_position target.callbacks)
                        (by_position nested.callbacks)
                    with
                    | Ok pairs ->
                        List.concat_map pairs ~f:(fun (t, n) ->
                            let count =
                              Int.min (List.length (names t)) (List.length (names n))
                            in
                            List.zip_exn
                              (List.take (names t) count)
                              (List.take (names n) count))
                    | Unequal_lengths -> []
                  in
                  let value x =
                    List.find_map prepared.prepared_implicit
                      ~f:(fun (source, raven, _, _, _) ->
                        Option.some_if (String.equal source x)
                          (R.Expr.var ~loc:l (Translate_context.name ~loc:l raven)))
                  in
                  let implicits =
                    List.find_map
                      [
                        lambda.lambda_procedure;
                        target.name ^ "."
                        ^ (Qualified_name.of_string lambda.lambda_procedure).name;
                      ]
                      ~f:
                        (List.Assoc.find s.tables.procedure_implicits ~equal:String.equal)
                    |> Option.value ~default:[]
                  in
                  (* The longest prefix of its implicit parameters that are tied. *)
                  List.map implicits ~f:(fun y ->
                      Option.bind (List.Assoc.find pairs y ~equal:String.equal) ~f:value)
                  |> List.take_while ~f:Option.is_some
                  |> List.filter_opt
              | _ -> []
            in
            let call =
              R.Expr.call ~loc:l
                (qualified_name ~loc:l procedure)
                (forwarded.prepared_args @ tied_values)
            in
            State.return
              ((match targets with
               | [] -> R.Stmt.call ~loc:l call
               | targets -> R.Stmt.assign ~loc:l targets (R.Stmt.expr_rhs call))
              :: outcome)
        in
        (* The environment holds values the caller had, which their types admit. *)
        let admitted =
          match prepared.prepared_args with
          | closure :: _ ->
              List.filter_map
                (List.zip_exn (captured_values lambda closure) lambda.lambda_captured)
                ~f:(fun (value, (_, typ)) ->
                  Option.map (Datatypes.admissible ~loc:l given.types typ value)
                    ~f:(fun fact -> R.Stmt.assume ~loc:l (R.Spec.make fact)))
          | [] -> []
        in
        let procedure =
          R.Member.callable
            (R.Callable.proc ~loc:l ~formals:prepared.prepared_formals
               ~returns:prepared.prepared_returns (ident ~loc:l name)
               (Some (admitted @ body)))
        in
        outer
        @
        match nested_members with
        | None -> [ procedure ]
        | Some (nested, members) ->
            let parameter = ident ~loc:l Polymorphic_functions.closure_parameter in
            List.return
            @@ R.Member.module_ ~loc:l
                 ~params:
                   [
                     ( parameter,
                       qualified_name ~loc:l
                         (Polymorphic_functions.interface_at
                            ~base:(String.concat ~sep:"." path) nested) );
                   ]
                 ~implements:
                   [
                     (* The signature, a member of the interface the closure implements. *)
                     ( qualified_name ~loc:l
                         (Polymorphic_functions.nested_signature callback),
                       [
                         R.Type.named ~loc:l
                           (qualified_name ~loc:l Polymorphic_functions.closure_parameter)
                           [];
                       ] );
                   ]
                 (ident ~loc:l (Polymorphic_functions.nested_member callback))
                 (members @ [ procedure ]))
  in
  State.return
    ( R.Member.module_ ~loc:l
        ~implements:
          [ (qualified_name ~loc:l (Polymorphic_functions.interface_at worker), []) ]
        (ident ~loc:l request.closure_name)
        (dictionaries @ environment_types @ predicates @ List.concat procedures),
      (* The closure implements its worker's interface, emitted with the worker. *)
      (worker.name :: request.closure_dictionaries)
      @ List.concat_map request.closure_lambdas ~f:(fun lambda ->
          lambda.lambda_procedure
          :: Option.value_map lambda.lambda_worker ~default:[] ~f:(fun target ->
              [ target.name ])) )
