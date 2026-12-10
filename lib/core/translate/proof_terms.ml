(** Ghost code: lemma and predicate calls, proof expressions, and access and return
    proofs. *)

open Base
open Translate_context
open Spec_terms

(** The latest binding of each variable in [scope]. *)
let latest scope =
  List.fold (List.rev scope) ~init:[] ~f:(fun acc (x, b) ->
      (x, b) :: List.Assoc.remove acc x ~equal:String.equal)

(** The environment of a contract term in code with the variables in [scope]. *)
let env_of_scope ctx scope =
  {
    ctx;
    var_types =
      List.filter_map scope ~f:(fun (x, (_, t)) -> Option.map t ~f:(fun t -> (x, t)));
    logical_definition = false;
    data = ctx.given.types;
    funcs = ctx.given.spec_funcs;
    vars = List.map scope ~f:(fun (x, (raven, _)) -> (x, Raven raven));
  }

(** The latest binding of each variable in scope. *)
let scope = State.map State.get_scope ~f:latest

(** The environment of a contract term written in code, as an invariant, with the
    variables in scope. *)
let scope_env ctx = State.map scope ~f:(env_of_scope ctx)

(** Mask entries identify resources and an optional argument prefix. *)
let mask_entry env (term : S.term) =
  let open State.Syntax in
  let at = term.term_loc in
  let l = loc at in
  let head, arguments = spine term [] in
  let wildcard () = R.Expr.var ~loc:l (name ~loc:l "_") in
  let source_wildcard = S.is_mask_wildcard in
  let prefix types =
    if List.length arguments > List.length types then
      State.of_result (error at "Too many arguments in an opens entry")
    else
      let supplied =
        List.take_while arguments ~f:(fun term -> not (source_wildcard term))
      in
      let+ values =
        State.all
          (List.zip_exn (List.take types (List.length supplied)) supplied)
          ~f:(fun (typ, argument) -> expected_formula env (Some typ) argument)
      in
      if List.is_empty arguments then []
      else
        values
        @ List.init (List.length types - List.length supplied) ~f:(fun _ -> wildcard ())
  in
  match head.term_desc with
  | Tvar q ->
      begin match access_method env q with
      | Some (field, "frozen") ->
          begin match arguments with
          | [] ->
              let* family =
                State.frozen_field env.ctx.given ~at field.label.lbl_res
                  field.label.lbl_name
              in
              let+ family =
                State.of_result (Report.expect ~at "The shared field family" family)
              in
              (qualified_name ~loc:l (family ^ ".frozen"), [])
          | [ owner ] ->
              let* expected = State.of_result (equality_term_type env term) in
              let+ family, receiver, _ =
                frozen_selection ~expected env field term owner
              in
              (qualified_name ~loc:l (family ^ ".frozen"), [ receiver ])
          | _ ->
              State.of_result
                (error at
                   "A Frozen opens entry names its family or cell: Value.frozen cell")
          end
      | Some _ ->
          State.of_result (error at "An opens entry must name a predicate or invariant")
      | None ->
          let key = logical_key env q in
          begin match List.Assoc.find env.ctx.given.preds key ~equal:String.equal with
          | Some (target, types) ->
              let* instance =
                State.of_result (predicate_instance env ~at ~key ~target arguments)
              in
              let types =
                Option.value_map instance ~default:types ~f:(fun (worker, parameters) ->
                    Generic_parameters.parameter_types worker parameters)
              in
              let types =
                if
                  List.Assoc.mem env.ctx.given.shared.persistent key ~equal:String.equal
                  || List.Assoc.mem env.ctx.given.shared.persistent target
                       ~equal:String.equal
                then
                  List.take types
                    (Option.value
                       (List.Assoc.find env.ctx.given.proof_support.predicate_inputs key
                          ~equal:String.equal)
                       ~default:(List.length types))
                else types
              in
              let* target = predicate_target env ~at ~key ~target arguments in
              let+ arguments = prefix types in
              (qualified_name ~loc:l target, arguments)
          | None ->
              begin match logical_signature env q with
              | Some signature ->
                  let* signature =
                    instantiate_proof_signature env ~at signature arguments
                  in
                  let+ arguments = prefix signature.lemma_inputs in
                  (qualified_name ~loc:l signature.lemma_raven, arguments)
              | None -> State.of_result (error at "Unknown resource in opens clause")
              end
          end
      end
  | _ -> State.of_result (error at "An opens entry must name a predicate or invariant")

let invariant_ancestry env ancestry =
  let open State.Syntax in
  match ancestry with
  | None -> State.return None
  | Some ancestry ->
      (* Raven reads the clause as a parent in a module and a promise in an interface. *)
      let+ target, arguments = mask_entry env (S.ancestry_application ancestry) in
      Some (target, arguments)

let contract_opens env contract =
  let open State.Syntax in
  match Option.bind contract ~f:(fun (contract : S.contract) -> contract.opens) with
  | None -> State.return None
  | Some (at, entries) ->
      let+ entries = State.all entries ~f:(mask_entry env) in
      Some (loc at, entries)

let merge_opens ~at explicit attribute =
  match (explicit, attribute) with
  | None, opens | opens, None -> Ok opens
  | Some (_, []), Some (_, []) -> Ok explicit
  | Some _, Some _ ->
      error at
        "The contract's opens clause conflicts with the signature's empty opens attribute"

(** [opens] with [entries] added; a clause derived from preconditions becomes explicit. *)
let add_opens ~l opens entries =
  match (opens, entries) with
  | _, [] -> opens
  | None, entries -> Some (l, entries)
  | Some (at, existing), entries -> Some (at, existing @ entries)

let field_proof_signature env (term : S.term) kind method_ =
  let head, arguments = spine term [] in
  let prefix_count = if String.equal method_ "transfer" then 3 else 1 in
  let partial =
    match head.term_desc with
    | Tvar qualified when List.length arguments >= prefix_count ->
        let prefix = List.take arguments prefix_count in
        let application =
          List.fold prefix ~init:head ~f:(fun fn arg ->
              S.{ term with term_desc = Tapply (fn, arg) })
        in
        Some (qualified, prefix, application)
    | _ -> None
  in
  Option.bind partial ~f:(fun (qualified, prefix, partial) ->
      Option.bind
        (Result.ok (equality_term_type env partial))
        ~f:(fun partial_type ->
          let remaining, result = Proof_types.function_arguments partial_type in
          let outputs =
            match (kind, method_) with
            | S.Relaxed, "snapshot" ->
                begin match Types.get_desc result with
                | Ttuple [ (_, event); (_, entries) ] -> Some [ event; entries ]
                | _ -> None
                end
            | S.Relaxed, "observe"
            | S.Frozen, "snapshot"
            | _, ("publish" | "release" | "release_private") ->
                Some [ result ]
            | S.Frozen, "observe"
            | ( _,
                ( "freeze" | "split" | "reconcile" | "duplicate" | "acquire" | "adopt"
                | "transfer" ) ) ->
                Some []
            | _ -> None
          in
          Option.bind outputs ~f:(fun outputs ->
              Option.map
                (Result.ok (Result.all (List.map prefix ~f:(equality_term_type env))))
                ~f:(fun prefix_types ->
                  {
                    lemma_raven = qualid_key qualified;
                    lemma_constant = false;
                    lemma_generic = None;
                    lemma_inputs = prefix_types @ remaining;
                    lemma_implicit_count = 0;
                    lemma_outputs = outputs;
                  }))))

(** A call of a checked proof lemma, separate from logical function applications. *)
let lemma_call ?expected env (t : S.term) =
  let open State.Syntax in
  let head, args = spine t [] in
  let field_method =
    match head.term_desc with Tvar q -> access_method env q | _ -> None
  in
  match (head.term_desc, field_method) with
  | Tvar (Qid id), _ when List.Assoc.mem env.vars id.pid_str ~equal:String.equal ->
      State.of_result (error id.pid_loc "A local proof value cannot be called as a lemma")
  | Tvar (Qdot (Qid ghost, operation)), None
    when String.equal ghost.pid_str "Ghost"
         && String.equal operation.pid_str "merge_views" ->
      let at = t.term_loc in
      let* () =
        if List.length args = 3 then State.return ()
        else
          State.of_result
            (error at "Ghost.merge_views expects an owner and two visibility views")
      in
      let* owner_type = State.of_result (Source.ghost_type env.ctx.given.env ~at) in
      let* output =
        State.of_result
          (Source.infer_logical_expression env.ctx.given.env
             ~functions:(List.map env.funcs ~f:fst)
             ~variables:(Logical_context.variables env)
             t)
      in
      let+ arguments = typed_arguments env ~at [ owner_type; output; output ] args in
      ( Visibility_contract.call ~loc:(loc at) ~module_name:Execution_contract.module_name
          "visibility_union" arguments,
        [ output ] )
  | Tvar (Qdot (Qid ghost, operation)), None
    when String.equal ghost.pid_str "Ghost"
         && String.equal operation.pid_str "weaken_view" ->
      let at = t.term_loc in
      let* () =
        if List.length args = 3 then State.return ()
        else
          State.of_result
            (error at "Ghost.weaken_view expects an owner and two visibility views")
      in
      let* owner_type = State.of_result (Source.ghost_type env.ctx.given.env ~at) in
      let* view_type = State.of_result (visibility_view_type env.ctx.given ~at) in
      let+ arguments =
        typed_arguments env ~at [ owner_type; view_type; view_type ] args
      in
      ( Visibility_contract.weaken ~loc:(loc at)
          ~module_name:Execution_contract.module_name (List.nth_exn arguments 0)
          (List.nth_exn arguments 1) (List.nth_exn arguments 2),
        [] )
  | Tvar _, Some (field, method_) ->
      let* signature =
        State.of_result
          (Report.expect ~at:t.term_loc "A shared-field proof operation"
             (field_proof_signature env t field.Access_fields.kind method_))
      in
      if List.length args <> List.length signature.lemma_inputs then
        State.of_result (error t.term_loc "Incorrect shared-field operation arguments")
      else
        let execution_prefix =
          match field.kind with
          | S.Frozen ->
              List.mem
                [ "freeze"; "release"; "release_private"; "observe"; "adopt" ]
                method_ ~equal:String.equal
          | S.Relaxed ->
              List.mem
                [ "publish"; "release"; "acquire"; "adopt" ]
                method_ ~equal:String.equal
        in
        let* prefix, owner, rest =
          match (method_, args) with
          | "transfer", source :: target :: owner :: rest ->
              let* source = formula env source in
              let+ target = formula env target in
              ([ source; target ], owner, rest)
          | _, owner :: rest when execution_prefix ->
              let+ executing =
                State.of_result
                  (Report.expect ~at:t.term_loc
                     "An executing context for field publication"
                     env.ctx.given.execution_owner)
              in
              ([ executing ], owner, rest)
          | _, owner :: rest -> State.return ([], owner, rest)
          | _ ->
              State.of_result
                (error t.term_loc "A shared-field operation needs its field owner")
        in
        let expected = Generic_parameters.aggregate signature.lemma_outputs in
        let* family, receiver, selected = field_selection ~expected env field t owner in
        let+ rest = State.all rest ~f:(formula env) in
        let native_method =
          match (field.kind, method_) with
          | S.Frozen, "freeze" -> "freeze_owned"
          | S.Relaxed, "observe" -> "observation"
          | _ -> method_
        in
        ( R.Expr.call ~loc:(loc t.term_loc)
            (qualified_name ~loc:(loc t.term_loc) (family ^ "." ^ native_method))
            (prefix @ (receiver :: selected :: rest)),
          signature.lemma_outputs )
  | Tvar q, None ->
      let display = qualid_key q in
      begin match
        Option.first_some
          (resource_operation ~lemma:true env q)
          (List.Assoc.find env.ctx.given.proof_lemmas (logical_key env q)
             ~equal:String.equal)
      with
      | None ->
          State.of_result
            (error head.term_loc (Printf.sprintf "Unknown lemma %s" display))
      | Some signature ->
          let maximum = List.length signature.lemma_inputs in
          let minimum = maximum - signature.lemma_implicit_count in
          let arity = List.length args in
          if arity < minimum || arity > maximum then
            State.of_result
              (error t.term_loc
                 (if minimum = maximum then
                    Printf.sprintf "Lemma %s expects %d arguments" display maximum
                  else
                    Printf.sprintf "Lemma %s expects between %d and %d arguments" display
                      minimum maximum))
          else
            let* signature =
              instantiate_proof_signature env ~at:t.term_loc ?expected signature args
            in
            let+ args =
              typed_arguments env ~at:t.term_loc
                (List.take signature.lemma_inputs arity)
                args
            in
            ( R.Expr.call ~loc:(loc t.term_loc)
                (qualified_name ~loc:(loc t.term_loc) signature.lemma_raven)
                args,
              signature.lemma_outputs )
      end
  | _ -> State.of_result (error t.term_loc "Expected a lemma applied to its arguments")

(** Existentials are named by their declaration in the predicate, including those nested
    inside a match or another logical connective. *)
let rec predicate_existentials (t : S.term) =
  match t.term_desc with
  | Ttrue | Tfalse | Tconst _ | Tvar _ -> []
  | Tquant (Texists, bindings, _, body) -> bindings @ predicate_existentials body
  | Tquant (Tforall, _, _, body)
  | Tcomprehension (_, body)
  | Tattr (_, body)
  | Tcast (body, _)
  | Told body
  | Tfield (body, _) ->
      predicate_existentials body
  | Tapply (a, b) | Tinfix (a, _, b) | Tlet (_, a, b) ->
      predicate_existentials a @ predicate_existentials b
  | Tif (c, a, b) ->
      predicate_existentials c @ predicate_existentials a @ predicate_existentials b
  | Tmatch (scrutinee, cases) ->
      predicate_existentials scrutinee
      @ List.concat_map cases ~f:(fun (_, body) -> predicate_existentials body)
  | Ttuple ts -> List.concat_map ts ~f:predicate_existentials
  | Trecord (base, fields) ->
      List.concat_map (S.record_terms base fields) ~f:predicate_existentials

let unfold_result_types env (t : S.term) witnesses =
  let head, args = spine t [] in
  match head.term_desc with
  | Tvar q when List.Assoc.mem env.ctx.given.preds (logical_key env q) ~equal:String.equal
    ->
      let key = logical_key env q in
      let display = qualid_key q in
      let* () =
        if List.mem env.ctx.given.proof_support.opaque_predicates key ~equal:String.equal
        then
          error head.term_loc
            "The definition of this predicate is hidden by its module signature"
        else Ok ()
      in
      begin match
        List.Assoc.find env.ctx.given.predicate_bodies key ~equal:String.equal
      with
      | None -> Ok None
      | Some body ->
          let* target, _ =
            Report.expect ~at:t.term_loc ("The predicate " ^ key)
              (List.Assoc.find env.ctx.given.preds key ~equal:String.equal)
          in
          let* instance = predicate_instance env ~at:t.term_loc ~key ~target args in
          let variables =
            Option.value_map instance ~default:[] ~f:(fun (worker, _) ->
                List.filter_map worker.Generic_parameters.variables ~f:(fun variable ->
                    match Types.get_desc variable with
                    | Tvar (Some name) -> Some (name, variable)
                    | _ -> None))
          in
          let bindings = predicate_existentials body.definition in
          let* types =
            all witnesses ~f:(fun (witness : S.id) ->
                match
                  List.filter bindings ~f:(fun (id, _) ->
                      String.equal id.S.pid_str witness.pid_str)
                with
                | [] ->
                    error witness.pid_loc
                      (Printf.sprintf "Predicate %s has no existential named %s" display
                         witness.pid_str)
                | [ (_, Some ty) ] ->
                    let* ty =
                      Source.ocaml_type ~variables body.environment ~at:witness.pid_loc ty
                    in
                    let ty =
                      match instance with
                      | None -> ty
                      | Some (worker, arguments) ->
                          List.hd_exn
                            (Generic_parameters.parameter_types
                               { worker with parameters = [ ty ] }
                               arguments)
                    in
                    Ok (Some (body.project_type ty))
                | [ (_, None) ] ->
                    error witness.pid_loc "An existential variable needs a type"
                | _ ->
                    error witness.pid_loc
                      (Printf.sprintf "Existential name %s is ambiguous in predicate %s"
                         witness.pid_str display))
          in
          Ok (Some types)
      end
  | _ -> error t.term_loc "Expected a predicate applied to its arguments"

(** The names of the existentials of the predicate that [t] applies, which unfolding it
    into a witness record binds. *)
let existential_names env (t : S.term) =
  let head, _ = spine t [] in
  let existentials =
    match head.term_desc with
    | Tvar q ->
        Option.value_map ~default:[]
          (List.Assoc.find env.ctx.given.predicate_bodies (logical_key env q)
             ~equal:String.equal)
          ~f:(fun body -> List.map (predicate_existentials body.definition) ~f:fst)
    | _ -> []
  in
  List.rev
    (List.fold existentials ~init:[] ~f:(fun names (id : S.id) ->
         if List.exists names ~f:(fun (n : S.id) -> String.equal n.pid_str id.pid_str)
         then names
         else id :: names))

(** The data type, constructor and fields of the existential [id] of the predicate that
    [t] applies, if it is a logical record. *)
let existential_record env (t : S.term) (id : S.id) =
  match unfold_result_types env t [ id ] with
  | Ok (Some [ Some ty ]) -> Option.map (logical_record env ty) ~f:(fun r -> (ty, r))
  | _ -> None

(** The only existential of the predicate that [t] applies, if it is a logical record. *)
let record_existential env (t : S.term) =
  match existential_names env t with
  | [ id ] -> Option.map (existential_record env t id) ~f:(fun r -> (id, r))
  | _ -> None

(** A fold's witness [value] for the existential [id], one per field of a record. *)
let expand_witness env (t : S.term) ((id : S.id), (value : S.term)) =
  match existential_record env t id with
  | None ->
      let expected =
        match record_existential env t with
        | Some (record, (_, (_, _, fields))) ->
            List.find_map fields ~f:(fun (label, typ) ->
                Option.some_if
                  (String.equal id.pid_str (existential_field record.pid_str label))
                  typ)
        | None ->
            begin match unfold_result_types env t [ id ] with
            | Ok (Some [ typ ]) -> typ
            | Ok _ | Error _ -> None
            end
      in
      Ok [ (id, value, expected) ]
  | Some (ty, (_, _, fields)) ->
      let* () =
        Source.check_logical_expression
          ~type_variables:(source_type_variables env.ctx.given)
          env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
          ~variables:env.var_types ~expected:ty value
      in
      Ok
        (List.map fields ~f:(fun (label, typ) ->
             ( S.mk_id ~loc:id.pid_loc (existential_field id.pid_str label),
               S.mk_term
                 (Tfield (value, Qid (S.mk_id ~loc:value.term_loc label)))
                 value.term_loc,
               Some typ )))

(** The witnesses that a fold's last argument [t] gives, if it is a witness record [w] or
    one updated, [{ w with f = e }]: its fields, as [w.f], or their updates. *)
let record_witnesses env (t : S.term) =
  let fields (w : S.id) =
    Option.map (state_fields env w.pid_str) ~f:(fun fields ->
        List.map fields ~f:(fun (field, _) ->
            let field = S.mk_id ~loc:w.pid_loc field in
            ( field,
              S.mk_term (Tfield (S.mk_term (Tvar (Qid w)) w.pid_loc, Qid field)) w.pid_loc
            )))
  in
  match t.term_desc with
  | Tvar (Qid w) -> Ok (fields w)
  | Trecord (Some { term_desc = Tvar (Qid w); _ }, updates) ->
      begin match fields w with
      | None -> error t.term_loc "Only a witness record can be updated"
      | Some fields ->
          let* (_ : unit list) =
            all updates ~f:(fun ((field : S.id), _) ->
                if
                  List.exists fields ~f:(fun (f, _) ->
                      String.equal f.pid_str field.pid_str)
                then Ok ()
                else
                  error field.pid_loc
                    (Printf.sprintf "The witness record %s has no field %s" w.pid_str
                       field.pid_str))
          in
          Ok
            (Some
               (List.map fields ~f:(fun ((f : S.id), value) ->
                    Option.value
                      (List.find updates ~f:(fun ((u : S.id), _) ->
                           String.equal u.pid_str f.pid_str))
                      ~default:(f, value))))
      end
  | _ -> Ok None

(** The fold or unfold [make] of [t]. A fold's last argument beyond the predicate's
    parameters is its only existential record, and otherwise a witness record. *)
let rec predicate_use env ~unfold t witnesses make =
  let open State.Syntax in
  match (witnesses, t.S.term_desc) with
  | [], Tapply (predicate, last) when not unfold ->
      begin match record_existential env predicate with
      | Some (id, _) when beyond_parameters env t ->
          predicate_use env ~unfold predicate [ (id, last) ] make
      | _ -> (
          let* record = State.of_result (record_witnesses env last) in
          match record with
          | Some witnesses -> predicate_use env ~unfold predicate witnesses make
          | None -> predicate_application env ~unfold t witnesses make)
      end
  | _ :: _, _ when not unfold ->
      (* Named fields of the only existential record supply those fields. *)
      begin match record_existential env t with
      | Some (id, (_, (_, _, fields)))
        when not
               (List.exists witnesses ~f:(fun ((w : S.id), _) ->
                    String.equal w.pid_str id.pid_str)) ->
          let* witnesses =
            State.all witnesses ~f:(fun ((field : S.id), value) ->
                if List.Assoc.mem fields field.pid_str ~equal:String.equal then
                  State.return
                    ( S.mk_id ~loc:field.pid_loc
                        (existential_field id.pid_str field.pid_str),
                      value )
                else
                  State.of_result
                    (error field.pid_loc
                       (Printf.sprintf "The existential record %s has no field %s"
                          id.pid_str field.pid_str)))
          in
          predicate_application env ~unfold t witnesses make
      | _ -> predicate_application env ~unfold t witnesses make
      end
  | _ -> predicate_application env ~unfold t witnesses make

(** Whether [t] applies a predicate to more arguments than it has parameters. *)
and beyond_parameters env t =
  let head, args = spine t [] in
  match head.term_desc with
  | Tvar q ->
      begin match
        List.Assoc.find env.ctx.given.preds (logical_key env q) ~equal:String.equal
      with
      | Some (_, types) -> List.length args > List.length types
      | None -> false
      end
  | _ -> false

and predicate_application env ~unfold t witnesses make =
  let open State.Syntax in
  let predicate = t in
  let head, args = spine t [] in
  match head.term_desc with
  | Tvar q when List.Assoc.mem env.ctx.given.preds (logical_key env q) ~equal:String.equal
    ->
      let key = logical_key env q in
      let* () =
        if List.mem env.ctx.given.proof_support.opaque_predicates key ~equal:String.equal
        then
          State.of_result
            (error head.term_loc
               "The definition of this predicate is hidden by its module signature")
        else if
          Option.exists
            (List.Assoc.find env.ctx.given.predicate_bodies key ~equal:String.equal)
            ~f:(fun body -> body.inline)
        then
          State.of_result
            (error head.term_loc
               "An inline predicate stands for its body and is never folded or unfolded")
        else State.return ()
      in
      let raven, types =
        List.Assoc.find_exn env.ctx.given.preds key ~equal:String.equal
      in
      let* raven = predicate_target env ~at:t.term_loc ~key ~target:raven args in
      let* args =
        predicate_arguments env ~at:t.term_loc ~display:(qualid_key q) key types args
      in
      let* witnesses =
        if unfold then
          State.return (List.map witnesses ~f:(fun (id, value) -> (id, value, None)))
        else
          State.of_result
            (Result.map ~f:List.concat (all witnesses ~f:(expand_witness env t)))
      in
      let+ witnesses =
        State.all witnesses ~f:(fun (id, t, expected) ->
            if unfold then
              State.of_result
                begin match
                  ( List.Assoc.find env.vars id.S.pid_str ~equal:String.equal,
                    t.S.term_desc )
                with
                | Some (Raven _), Tvar (Qid existential)
                  when Option.is_some (existential_record env predicate existential) ->
                    error existential.pid_loc
                      (Printf.sprintf
                         "Unfold into a record to bind the existential record %s, as let \
                          w = unfold p x"
                         existential.pid_str)
                | Some (Raven target), Tvar (Qid existential) ->
                    Ok
                      ( ident ~loc:(loc id.pid_loc) target,
                        R.Expr.var ~loc:(loc existential.pid_loc)
                          (name ~loc:(loc existential.pid_loc) existential.pid_str) )
                | None, _ ->
                    error id.pid_loc
                      (Printf.sprintf "Unbound proof variable %s" id.pid_str)
                | _ -> error t.term_loc "An unfold binding names an existential variable"
                end
            else
              let+ value = expected_formula env expected t in
              (ident ~loc:(loc id.pid_loc) id.pid_str, value))
      in
      let l = loc t.S.term_loc in
      make ~loc:l ?witnesses:(Some witnesses) (qualified_name ~loc:l raven) args
  | _ ->
      State.of_result (error t.term_loc "Expected a predicate applied to its arguments")

type proof_target = { target_name : string; target_type : Types.type_expr }

let atomic_proof_signature env t =
  let head, _ = spine t [] in
  match head.S.term_desc with
  | Tvar q ->
      Option.bind (atomic_method env q) ~f:(fun (signature, method_) ->
          if
            List.mem
              [ "bind"; "access"; "abort"; "commit"; "commit_raise" ]
              method_ ~equal:String.equal
          then
            Option.map (atomic_inputs signature method_) ~f:(fun (inputs, outputs) ->
                {
                  lemma_raven = qualid_key q;
                  lemma_constant = false;
                  lemma_generic = None;
                  lemma_inputs = inputs;
                  lemma_implicit_count = 0;
                  lemma_outputs = outputs;
                })
          else None)
  | _ -> None

let proof_call ?expected env t =
  let open State.Syntax in
  let head, args = spine t [] in
  match head.S.term_desc with
  | Tvar q when Option.is_some (atomic_proof_signature env t) ->
      let signature, method_ = Option.value_exn (atomic_method env q) in
      let* signature =
        instantiate_atomic_signature env ~at:t.term_loc ?expected signature method_ args
      in
      let inputs, outputs = Option.value_exn (atomic_inputs signature method_) in
      let* values = typed_arguments env ~at:t.term_loc inputs args in
      let* () =
        if
          String.equal method_ "bind"
          && not
               (Option.equal String.equal env.ctx.given.current_procedure
                  (Some signature.au_procedure))
        then
          State.of_result
            (error t.term_loc "An AU token can only be bound in its own procedure")
        else State.return ()
      in
      let l = loc t.term_loc in
      let* raising =
        if signature.au_raises then
          let+ typ = State.typ env.ctx ~at:t.term_loc outcome_type in
          Some typ
        else State.return None
      in
      let* values, raised_result =
        atomic_completion env ~at:t.term_loc signature method_ args values
      in
      let* passed =
        if String.equal method_ "bind" then State.return []
        else State.of_result (passed_arguments env ~at:t.term_loc signature)
      in
      let values =
        if String.equal method_ "bind" then []
        else
          atomic_arguments ~loc:l ?raising ?raised_result ~passed signature method_ values
      in
      let method_ =
        match method_ with
        | "bind" -> "bindAU"
        | "access" -> "openAU"
        | "abort" -> "abortAU"
        | "commit" | "commit_raise" -> "commitAU"
        | _ -> method_
      in
      let call = R.Expr.call ~loc:l (name ~loc:l method_) values in
      if
        (not (Poly.equal signature.au_context Execution_contract.No_context))
        && String.equal method_ "bindAU"
      then
        let* owner =
          State.of_result
            (Report.expect ~at:t.term_loc "The atomic call's execution owner"
               env.ctx.given.execution_owner)
        in
        let* held =
          match signature.au_context with
          | Execution_contract.Owner_and_held ->
              State.map
                (State.of_result
                   (Report.expect ~at:t.term_loc "The atomic call's entry holdings"
                      env.ctx.given.execution_entry_held))
                ~f:Option.some
          | No_context | Owner -> State.return None
        in
        let+ raw = State.fresh "au_raw_token" in
        ( R.Stmt.local ~loc:l ~ghost:true
            ~typ:
              (R.Type.atomic_token ~loc:l (qualified_name ~loc:l signature.au_procedure))
            ~init:(R.Stmt.expr_rhs call) (ident ~loc:l raw),
          R.Expr.tuple ~loc:l
            ([ R.Expr.var ~loc:l (name ~loc:l raw); owner ] @ Option.to_list held),
          outputs )
      else State.return ([], call, outputs)
  | _ ->
      State.map (lemma_call ?expected env t) ~f:(fun (call, outputs) ->
          ([], call, outputs))

(** [t] with the update operations on the current procedure's own atomic update that omit
    its arguments given them: the procedure's parameters, which must not be rebound where
    they are omitted. *)
let rec with_update_arguments env ~bound (t : S.term) =
  let ( let* ) = Result.( >>= ) in
  let ( let+ ) r f = Result.map r ~f in
  let return = Result.return in
  let sub ?(bound = bound) t = with_update_arguments env ~bound t in
  let at = t.S.term_loc in
  let* desc =
    match t.term_desc with
    | Ttrue | Tfalse | Tconst _ | Tvar _ -> return t.term_desc
    | Tfield (a, f) ->
        let+ a = sub a in
        S.Tfield (a, f)
    | Tapply _ ->
        (* An application is checked once, as a whole: not its partial applications. *)
        let head, args = spine t [] in
        let* head = match head.term_desc with Tvar _ -> return head | _ -> sub head in
        let+ args = Result.all (List.map args ~f:sub) in
        (List.fold args ~init:head ~f:(fun f a -> S.mk_term (Tapply (f, a)) at)).term_desc
    | Tinfix (a, op, b) ->
        let* a = sub a in
        let+ b = sub b in
        S.Tinfix (a, op, b)
    | Tif (c, a, b) ->
        let* c = sub c in
        let* a = sub a in
        let+ b = sub b in
        S.Tif (c, a, b)
    | Tquant (q, binders, triggers, body) ->
        let bound = List.map binders ~f:(fun (id, _) -> id.S.pid_str) @ bound in
        let* triggers =
          Result.all
            (List.map triggers ~f:(fun ts -> Result.all (List.map ts ~f:(sub ~bound))))
        in
        let+ body = sub ~bound body in
        S.Tquant (q, binders, triggers, body)
    | Tcomprehension ((x, ty), body) ->
        let+ body = sub ~bound:(x.pid_str :: bound) body in
        S.Tcomprehension ((x, ty), body)
    | Tattr (a, body) ->
        let+ body = sub body in
        S.Tattr (a, body)
    | Tlet (p, value, body) ->
        let* value = sub value in
        let+ body = sub ~bound:(S.pat_names p @ bound) body in
        S.Tlet (p, value, body)
    | Tmatch (scrutinee, cases) ->
        let* scrutinee = sub scrutinee in
        let+ cases =
          Result.all
            (List.map cases ~f:(fun (p, body) ->
                 let+ body = sub ~bound:(S.pat_names p @ bound) body in
                 (p, body)))
        in
        S.Tmatch (scrutinee, cases)
    | Tcast (a, ty) ->
        let+ a = sub a in
        S.Tcast (a, ty)
    | Ttuple ts ->
        let+ ts = Result.all (List.map ts ~f:sub) in
        S.Ttuple ts
    | Trecord (base, fields) ->
        let* base =
          match base with
          | None -> return None
          | Some b ->
              let+ b = sub b in
              Some b
        in
        let+ fields =
          Result.all
            (List.map fields ~f:(fun (f, v) ->
                 let+ v = sub v in
                 (f, v)))
        in
        S.Trecord (base, fields)
    | Told a ->
        let+ a = sub a in
        S.Told a
  in
  let t = { t with term_desc = desc } in
  let head, args = spine t [] in
  match head.term_desc with
  | Tvar q ->
      begin match atomic_method env q with
      | Some (signature, method_)
        when Option.equal String.equal env.ctx.given.current_procedure
               (Some signature.au_procedure)
             && List.mem
                  [
                    "access";
                    "abort";
                    "commit";
                    "commit_raise";
                    "pending";
                    "committed";
                    "raised";
                  ]
                  method_ ~equal:String.equal -> begin
          let defaults = env.ctx.given.own_update_arguments in
          match (Translate_context.atomic_inputs signature method_, args) with
          | Some (inputs, _), token :: rest
            when List.length inputs - List.length args = List.length signature.au_inputs
                 && List.length defaults = List.length signature.au_inputs ->
              begin match List.find defaults ~f:(List.mem bound ~equal:String.equal) with
              | Some x ->
                  error at
                    (Printf.sprintf
                       "%s is rebound here: give the update's arguments explicitly" x)
              | None ->
                  let var x = S.mk_term (Tvar (Qid (S.mk_id ~loc:at x))) at in
                  return
                    (List.fold
                       ((token :: List.map defaults ~f:var) @ rest)
                       ~init:head
                       ~f:(fun f a -> S.mk_term (Tapply (f, a)) at))
              end
          | _ -> return t
        end
      | _ -> return t
      end
  | _ -> return t

(** [with_update_arguments] throughout the proof [p]. *)
let rec proof_with_update_arguments env ~bound (p : S.proof_expr) =
  let ( let* ) = Result.( >>= ) in
  let ( let+ ) r f = Result.map r ~f in
  let term ?(bound = bound) t = with_update_arguments env ~bound t in
  let proof ?(bound = bound) p = proof_with_update_arguments env ~bound p in
  let+ desc =
    match p.proof_desc with
    | Proof_value t ->
        let+ t = term t in
        S.Proof_value t
    | Proof_assert t ->
        let+ t = term t in
        S.Proof_assert t
    | Proof_cut t ->
        let+ t = term t in
        S.Proof_cut t
    | Proof_unfold (t, names) ->
        let+ t = term t in
        S.Proof_unfold (t, names)
    | Proof_fold (t, witnesses) ->
        let* t = term t in
        let+ witnesses =
          Result.all
            (List.map witnesses ~f:(fun (x, w) ->
                 let+ w = term w in
                 (x, w)))
        in
        S.Proof_fold (t, witnesses)
    | Proof_let (pattern, value, body) ->
        let* value = proof value in
        let+ body = proof ~bound:(S.pat_names pattern @ bound) body in
        S.Proof_let (pattern, value, body)
    | Proof_seq (a, b) ->
        let* a = proof a in
        let+ b = proof b in
        S.Proof_seq (a, b)
    | Proof_if (c, a, b) ->
        let* c = term c in
        let* a = proof a in
        let+ b = proof b in
        S.Proof_if (c, a, b)
    | Proof_match (t, cases) ->
        let* t = term t in
        let+ cases =
          Result.all
            (List.map cases ~f:(fun (pattern, body) ->
                 let+ body = proof ~bound:(S.pat_names pattern @ bound) body in
                 (pattern, body)))
        in
        S.Proof_match (t, cases)
  in
  { p with proof_desc = desc }

(** The names an outline step imports from earlier ones. *)
let imported_names (outline : Annotation.outline option) =
  Option.value_map outline ~default:[] ~f:(fun o ->
      List.concat_map o.Annotation.imports ~f:(fun (_, pattern) -> S.pat_names pattern))

(** [body] with a delegation, [X.delegate token step arguments] as its value, expanded:
    the update is opened, the step runs with the arguments, and the update commits with
    its result, or with its exception if it raised. *)
let rec delegated env ~operation ~outcome (body : S.proof_expr) =
  match body.proof_desc with
  | Proof_let (pattern, value, rest) ->
      Result.map (delegated env ~operation ~outcome rest) ~f:(fun rest ->
          { body with proof_desc = Proof_let (pattern, value, rest) })
  | Proof_seq (first, rest) ->
      Result.map (delegated env ~operation ~outcome rest) ~f:(fun rest ->
          { body with proof_desc = Proof_seq (first, rest) })
  | Proof_value t -> begin
      let at = t.term_loc in
      match spine t [] with
      | ( { term_desc = Tvar (Qdot (parent, { pid_str = "delegate"; _ }) as q); _ },
          [ token; { term_desc = Tvar (Qid step); _ }; arguments ] )
        when String.equal step.pid_str operation ->
          begin match atomic_method env q with
          | None -> Ok body
          | Some (signature, _) ->
              let term desc = S.mk_term desc at in
              let var x = term (Tvar (Qid (S.mk_id ~loc:at x))) in
              let method_ name = term (Tvar (Qdot (parent, S.mk_id ~loc:at name))) in
              let apply f args =
                List.fold args ~init:f ~f:(fun f a -> term (Tapply (f, a)))
              in
              let proof desc = { S.proof_desc = desc; proof_loc = body.proof_loc } in
              let pid x = { S.pat_desc = Pid (S.mk_id ~loc:at x); pat_loc = at } in
              let result = "delegated_result" and raised = "delegated_outcome" in
              let commit =
                proof (Proof_value (apply (method_ "commit") [ token; var result ]))
              in
              let completion =
                if not outcome then commit
                else if signature.au_raises then
                  let constructor name argument =
                    {
                      S.pat_desc = Pconstr (Qid (S.mk_id ~loc:at name), argument);
                      pat_loc = at;
                    }
                  in
                  proof
                    (Proof_match
                       ( var raised,
                         [
                           (constructor "None" None, commit);
                           ( constructor "Some" (Some (pid "delegated_exception")),
                             proof
                               (Proof_value
                                  (apply (method_ "commit_raise")
                                     [ token; var "delegated_exception" ])) );
                         ] ))
                else
                  proof
                    (Proof_seq
                       ( proof
                           (Proof_assert
                              (term
                                 (Tinfix
                                    ( var raised,
                                      S.mk_id ~fixity:Infix ~loc:at "===",
                                      var "None" )))),
                         commit ))
              in
              let invoked =
                if outcome then
                  { S.pat_desc = Ptuple [ pid result; pid raised ]; pat_loc = at }
                else pid result
              in
              Ok
                (proof
                   (Proof_let
                      ( pid "delegated_values",
                        proof (Proof_value (apply (method_ "access") [ token ])),
                        proof
                          (Proof_let
                             ( invoked,
                               proof (Proof_value (apply (var operation) [ arguments ])),
                               proof
                                 (Proof_seq (completion, proof (Proof_value (var result))))
                             )) )))
          end
      | _ -> Ok body
    end
  | _ -> Ok body

(** [body] with what it opens by a lemma that another closes, and does not close itself,
    closed before its result or its first cut: the closing lemma is called with the
    opening one's arguments and results. *)
let closed env (body : S.proof_expr) =
  let closers = env.ctx.given.proof_support.lemma_closers in
  let call (t : S.term) =
    match spine t [] with
    | { term_desc = Tvar (Qid f); _ }, args -> Some (f.pid_str, args)
    | _ -> None
  in
  (* The names that a closing call in [p] is given. *)
  let rec closing_names (p : S.proof_expr) =
    let of_term (t : S.term) =
      match call t with
      | Some (f, args)
        when List.exists closers ~f:(fun (_, closer) -> String.equal closer f) ->
          List.filter_map args ~f:(fun (a : S.term) ->
              match a.term_desc with Tvar (Qid x) -> Some x.pid_str | _ -> None)
      | _ -> []
    in
    match p.proof_desc with
    | Proof_value t -> of_term t
    | Proof_assert _ | Proof_cut _ | Proof_fold _ | Proof_unfold _ -> []
    | Proof_let (_, a, b) | Proof_seq (a, b) | Proof_if (_, a, b) ->
        closing_names a @ closing_names b
    | Proof_match (_, cases) -> List.concat_map cases ~f:(fun (_, p) -> closing_names p)
  in
  let closed_names = closing_names body in
  (* The opens of [p]'s spine that nothing closes, as closing calls, innermost first. *)
  let rec opens (p : S.proof_expr) =
    match p.proof_desc with
    | Proof_let (pattern, { proof_desc = Proof_value value; _ }, rest) -> begin
        let results =
          match pattern.pat_desc with
          | Pid x -> Some [ x ]
          | Ptuple ps ->
              Option.all
                (List.map ps ~f:(fun (p : S.pat) ->
                     match p.pat_desc with Pid x -> Some x | _ -> None))
          | _ -> None
        in
        let opened =
          match (call value, results) with
          | Some (f, args), Some results ->
              Option.bind (List.Assoc.find closers f ~equal:String.equal)
                ~f:(fun closer ->
                  if
                    List.exists results ~f:(fun (x : S.id) ->
                        List.mem closed_names x.pid_str ~equal:String.equal)
                  then None
                  else
                    let at = value.term_loc in
                    let var (x : S.id) = S.mk_term (Tvar (Qid x)) at in
                    Some
                      (List.fold
                         (args @ List.map results ~f:var)
                         ~init:(S.mk_term (Tvar (Qid (S.mk_id ~loc:at closer))) at)
                         ~f:(fun f a -> S.mk_term (Tapply (f, a)) at)))
          | _ -> None
        in
        opens rest @ Option.to_list opened
      end
    | Proof_let (_, _, rest) | Proof_seq (_, rest) -> opens rest
    | _ -> []
  in
  let closes = opens body in
  let proof ~at desc = { S.proof_desc = desc; proof_loc = at } in
  let close_before (p : S.proof_expr) =
    List.fold (List.rev closes) ~init:p ~f:(fun p close ->
        proof ~at:p.proof_loc
          (Proof_seq (proof ~at:close.S.term_loc (Proof_value close), p)))
  in
  let rec place (p : S.proof_expr) =
    match p.proof_desc with
    | Proof_seq ({ proof_desc = Proof_cut _; _ }, _) | Proof_value _ -> close_before p
    | Proof_let (pattern, value, rest) ->
        { p with proof_desc = Proof_let (pattern, value, place rest) }
    | Proof_seq (first, rest) -> { p with proof_desc = Proof_seq (first, place rest) }
    | _ -> p
  in
  if List.is_empty closes then body else place body

(** A cut by [t]: it is proved, and the rest is verified from it and the values of
    variables alone. *)
let cut env (t : S.term) =
  let open State.Syntax in
  let l = loc t.term_loc in
  let+ value = formula env t in
  (* A cut restates what contracts carry implicitly: the visibility context and the
     type facts of the program parameters. *)
  let implicit =
    if env.ctx.given.visibility_execution then
      Option.to_list
        (Option.map env.ctx.given.execution_owner
           ~f:(Execution_contract.visibility_context ~loc:l))
    else []
  in
  let typed =
    List.filter_map env.ctx.given.program_parameters ~f:(fun (raven, t) ->
        Datatypes.admissible ~loc:l env.ctx.given.types t
          (R.Expr.var ~loc:l (name ~loc:l raven)))
  in
  let value =
    List.fold (implicit @ typed) ~init:value ~f:(fun value resource ->
        R.Expr.binary ~loc:l And value resource)
  in
  R.Stmt.cut ~loc:l (R.Spec.make value)

(** Ghost annotations invoke checked proof operations. *)
let proof_statement env =
  let open State.Syntax in
  function
  | S.Fold t -> predicate_use env ~unfold:false t [] R.Stmt.fold
  | Unfold t -> predicate_use env ~unfold:true t [] R.Stmt.unfold
  | Fold_with (t, ws) -> predicate_use env ~unfold:false t ws R.Stmt.fold
  | Unfold_with (t, ws) -> predicate_use env ~unfold:true t ws R.Stmt.unfold
  | Assert t ->
      let+ value = formula env t in
      R.Stmt.assert_ ~loc:(loc t.term_loc) (R.Spec.make value)
  | Cut t -> cut env t
  | Ghost_call t ->
      let* call, outputs = lemma_call env t in
      if not (List.is_empty outputs) then
        State.of_result (error t.term_loc "Bind all the results of this lemma")
      else State.return (R.Stmt.call ~loc:(loc t.term_loc) call)

let proof_signature env (t : S.term) =
  let head, _ = spine t [] in
  match atomic_proof_signature env t with
  | Some _ as signature -> signature
  | None
    when List.mem
           [ "merge_views"; "weaken_view" ]
           (Option.value (ghost_operation t) ~default:"")
           ~equal:String.equal ->
      Option.map
        (Option.both
           (Result.ok (Source.ghost_type env.ctx.given.env ~at:t.term_loc))
           (Result.ok (visibility_view_type env.ctx.given ~at:t.term_loc)))
        ~f:(fun (owner, view) ->
          let merge =
            Option.equal String.equal (ghost_operation t) (Some "merge_views")
          in
          {
            lemma_raven =
              (Execution_contract.module_name
              ^ if merge then ".visibility_union" else ".visibility_weaken");
            lemma_constant = false;
            lemma_generic = None;
            lemma_inputs = [ owner; view; view ];
            lemma_outputs = (if merge then [ view ] else []);
            lemma_implicit_count = 0;
          })
  | None ->
      begin match head.term_desc with
      | Tvar (Qid id) when List.Assoc.mem env.vars id.pid_str ~equal:String.equal -> None
      | Tvar q ->
          begin match access_method env q with
          | Some (field, method_) ->
              field_proof_signature env t field.Access_fields.kind method_
          | None ->
              Option.first_some
                (resource_operation ~lemma:true env q)
                (List.Assoc.find env.ctx.given.proof_lemmas (logical_key env q)
                   ~equal:String.equal)
          end
      | _ -> None
      end

let instantiate_proof_call_signature ?expected env t signature =
  let open State.Syntax in
  let head, args = spine t [] in
  match head.S.term_desc with
  | Tvar q when Option.is_some (atomic_proof_signature env t) ->
      let atomic, method_ = Option.value_exn (atomic_method env q) in
      let* atomic =
        instantiate_atomic_signature env ~at:t.term_loc ?expected atomic method_ args
      in
      let+ inputs, outputs =
        State.of_result
          (Report.expect ~at:t.term_loc
             ("The signature of " ^ method_ ^ " of the instantiated atomic update")
             (atomic_inputs atomic method_))
      in
      { signature with lemma_inputs = inputs; lemma_outputs = outputs }
  | _ -> instantiate_proof_signature env ~at:t.term_loc ?expected signature args

let ghost_fpu env t =
  let open State.Syntax in
  let _, args = spine t [] in
  match args with
  | [ location; before; after ] ->
      begin match ghost_projection env location with
      | None ->
          State.of_result
            (error location.term_loc "Ghost.fpu needs a declared ghost field location")
      | Some (field, owner) ->
          let* field =
            instantiate_ghost_field env ~at:location.term_loc
              ?expected:(Option.first_some (term_type env before) (term_type env after))
              field owner
          in
          let* () =
            if resource_field env field then State.return ()
            else State.of_result (error t.term_loc "Ghost.fpu requires a resource field")
          in
          let* location = location_of ~expected:field.field_value env location in
          let value t =
            let* () =
              State.of_result
                (Source.check_logical_expression
                   ~type_variables:(source_type_variables env.ctx.given)
                   env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                   ~variables:(Logical_context.variables env)
                   ~expected:field.field_value t)
            in
            expected_formula env (Some field.field_value) t
          in
          let* before = value before in
          let+ after = value after in
          let l = loc t.S.term_loc in
          R.Stmt.call ~loc:l
            (R.Expr.call ~loc:l (name ~loc:l "fpu") [ location; before; after ])
      end
  | _ ->
      State.of_result (error t.term_loc "Ghost.fpu expects a location and two resources")

(** Initializers are attached only to fresh allocations. *)
let ghost_initializers env ~owner t =
  let open State.Syntax in
  let* entries =
    match list_literal t with
    | Some entries -> State.return entries
    | None ->
        State.of_result (error t.S.term_loc "Ghost initializers must be a list literal")
  in
  let* fields =
    State.all entries ~f:(fun entry ->
        match spine entry [] with
        | { term_desc = Tvar (Qdot (Qid m, op)); _ }, [ { term_desc = Tvar q; _ }; value ]
          when String.equal m.pid_str "Ghost" && String.equal op.pid_str "init" ->
            let at = S.qualid_loc q in
            begin match ghost_descriptor env q with
            | None -> State.of_result (error at "Unknown ghost field")
            | Some _ when shadowed_ghost_descriptor env q ->
                State.of_result (error at "This name shadows a ghost field descriptor")
            | Some field ->
                let* instance, field =
                  State.of_result
                    (let specialize value =
                       Generic_fields.specialize ~types:env.data
                         ~environment:env.ctx.given.env ~at ~owner:(Some owner) ~value
                         field
                     in
                     match specialize None with
                     | Ok _ as field -> field
                     | Error _ ->
                         let value_type =
                           match (term_type env value, value.term_desc) with
                           | None, Tcast (_, annotation) ->
                               Result.map
                                 (source_type env.ctx.given ~at:value.term_loc annotation)
                                 ~f:Option.some
                           | value_type, _ -> Ok value_type
                         in
                         Result.bind value_type ~f:specialize)
                in
                let* field =
                  match instance with
                  | None -> State.return field
                  | Some (worker, arguments) ->
                      let+ target =
                        State.value_instance env.ctx ~at ~target:worker.name ~arguments
                      in
                      {
                        field with
                        field_backend =
                          target ^ "."
                          ^ (Qualified_name.of_string field.field_backend).name;
                        field_parameters = [];
                      }
                in
                let* () = State.note_domain env.data field.field_value in
                let* () =
                  State.of_result
                    (if
                       Ctype.is_equal env.ctx.given.env false [ owner ]
                         [ field.field_owner ]
                     then Ok ()
                     else error at "This ghost field has a different owner type")
                in
                let* () =
                  State.of_result
                    (Source.check_logical_expression
                       ~type_variables:(source_type_variables env.ctx.given)
                       env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                       ~variables:env.var_types ~expected:field.field_value value)
                in
                let+ value = expected_formula env (Some field.field_value) value in
                ( ghost_field_name field,
                  ( qualified_name ~loc:(loc entry.term_loc) (ghost_field_name field),
                    Some value ) )
            end
        | _ -> State.of_result (error entry.term_loc "Expected Ghost.init field value"))
  in
  let+ () =
    match List.find_a_dup (List.map fields ~f:fst) ~compare:String.compare with
    | None -> State.return ()
    | Some _ ->
        State.of_result (error t.term_loc "A ghost field is initialized more than once")
  in
  List.map fields ~f:snd

let ghost_value_location ?expected env t =
  let open State.Syntax in
  match ghost_projection env t with
  | None ->
      State.of_result (error t.S.term_loc "Expected a declared ghost field location")
  | Some (field, _) when resource_field env field ->
      State.of_result
        (error t.term_loc "Ghost.read and Ghost.write require an ordinary value field")
  | Some (field, owner) ->
      let* field = instantiate_ghost_field env ~at:t.term_loc ?expected field owner in
      let+ location = location_of ~expected:field.field_value env t in
      (field, location)

(** Type information for lexical bindings; annotations resolve logical operations whose
    OCaml result type is not available. Raven checks every generated assignment. *)
let rec proof_value_types ?expected env (t : S.term) =
  let open State.Syntax in
  match proof_signature env t with
  | Some signature ->
      let+ signature = instantiate_proof_call_signature ?expected env t signature in
      List.map signature.lemma_outputs ~f:Option.some
  | None when Option.equal String.equal (prophecy_operation t) (Some "create") ->
      begin match expected with
      | Some expected ->
          let+ () =
            State.of_result
              (Source.check_logical_expression
                 ~type_variables:(source_type_variables env.ctx.given)
                 env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                 ~variables:env.var_types ~expected t)
          in
          [ Some expected ]
      | None ->
          State.of_result
            (error t.term_loc
               "Annotate the prophecy handle and predicted value when creating a prophecy")
      end
  | None ->
      begin match t.term_desc with
      | Ttuple ts -> State.all ts ~f:(proof_value_type env)
      | _ ->
          let+ ty = proof_value_type ?expected env t in
          [ ty ]
      end

and proof_value_type ?expected env (t : S.term) =
  let open State.Syntax in
  match (ghost_operation t, snd (spine t [])) with
  | Some "alloc", [ _ ] ->
      State.of_result
        (Result.map (Source.ghost_type env.ctx.given.env ~at:t.term_loc) ~f:Option.some)
  | Some "read", [ location ] ->
      let+ field, _ = ghost_value_location ?expected env location in
      Some field.field_value
  | _ -> (
      match t.term_desc with
      | Tcast (_, ty) ->
          let+ ty = State.of_result (source_type env.ctx.given ~at:t.term_loc ty) in
          Some ty
      | Tconst (Pconst_integer _) -> State.return (Some Predef.type_int)
      | Ttrue | Tfalse -> State.return (Some Predef.type_bool)
      | Tapply ({ term_desc = Tvar (Qid { pid_str = "Some"; _ }); _ }, value) ->
          let+ ty = proof_value_type env value in
          Option.map ty ~f:(fun ty -> Ctype.newconstr Predef.path_option [ ty ])
      | Ttuple [] -> State.return (Some Predef.type_unit)
      | Ttuple ts ->
          let+ ts = State.all ts ~f:(proof_value_type env) in
          Option.map (Option.all ts) ~f:(fun ts ->
              Btype.newgenty (Ttuple (List.map ts ~f:(fun ty -> (None, ty)))))
      | _ -> (
          match term_type env t with
          | Some ty -> State.return (Some ty)
          | None ->
              State.of_result
                (Result.map
                   (Source.infer_logical_expression
                      ~type_variables:(source_type_variables env.ctx.given)
                      env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                      ~variables:env.var_types t)
                   ~f:Option.some)))

let proof_pattern_parts (p : S.pat) = match p.pat_desc with Ptuple ps -> ps | _ -> [ p ]

let proof_binding_types env pattern inferred =
  let parts = proof_pattern_parts pattern in
  let inferred =
    match (parts, inferred) with
    | [ _ ], Some [] -> Some [ Some Predef.type_unit ]
    | [ _ ], Some (_ :: _ :: _ as ts) ->
        Some
          [
            Option.map (Option.all ts) ~f:(fun ts ->
                Btype.newgenty (Ttuple (List.map ts ~f:(fun ty -> (None, ty)))));
          ]
    | _ :: _ :: _, Some [ Some ty ] ->
        begin match Datatypes.desc env.data ty with
        | Ttuple ts -> Some (List.map ts ~f:(fun (_, ty) -> Some ty))
        | _ -> inferred
        end
    | _ -> inferred
  in
  let* () =
    match inferred with
    | Some ts when List.length ts <> List.length parts ->
        error pattern.S.pat_loc "The binding pattern does not match the proof results"
    | _ -> Ok ()
  in
  let inferred = Option.value inferred ~default:(List.map parts ~f:(fun _ -> None)) in
  let* bindings =
    all (List.zip_exn parts inferred) ~f:(fun ((p : S.pat), inferred) ->
        let* p, ty =
          match p.pat_desc with
          | Pcast (p, ty) ->
              let* ty = source_type env.ctx.given ~at:p.pat_loc ty in
              Ok (p, Some ty)
          | _ -> Ok (p, inferred)
        in
        match (p.pat_desc, ty) with
        | (Pid _ | Pwild), None ->
            error p.pat_loc "Add a type annotation to this proof binding"
        | Pid id, Some ty -> Ok (Some id, ty)
        | Pwild, Some ty -> Ok (None, ty)
        | _ ->
            error p.pat_loc "A proof let binding needs a variable or tuple of variables")
  in
  let ids =
    List.filter_map bindings ~f:(fun (id, _) -> Option.map id ~f:(fun id -> id.S.pid_str))
  in
  match List.find_a_dup ids ~compare:String.compare with
  | Some x -> error pattern.pat_loc (Printf.sprintf "Duplicate proof variable %s" x)
  | None -> Ok bindings

let proof_typed_env env bindings =
  List.fold bindings ~init:env ~f:(fun env (id, ty) ->
      match id with
      | None -> env
      | Some id ->
          {
            (bind env id.S.pid_str (Raven id.pid_str)) with
            var_types = (id.pid_str, ty) :: env.var_types;
          })

(** The value and type of the proof state, unit if there is none. *)
let proof_state ~at =
  State.gets (fun (s : State.state) ->
      Option.value s.carried.proof_state
        ~default:(unit_value ~loc:(loc at), Predef.type_unit))

let rec proof_pattern env (pattern : S.pat) ty value =
  match pattern.pat_desc with
  | Pwild -> Ok env
  | Pid id ->
      Ok
        {
          (bind env id.pid_str (Value value)) with
          var_types = (id.pid_str, ty) :: env.var_types;
        }
  | Pcast (pattern, annotation) ->
      let* expected = source_type env.ctx.given ~at:pattern.pat_loc annotation in
      if Ctype.is_equal env.ctx.given.env false [ expected ] [ ty ] then
        proof_pattern env pattern ty value
      else error pattern.pat_loc "The proof pattern has a different type from its input"
  | Ptuple [] when Ctype.is_equal env.ctx.given.env false [ ty ] [ Predef.type_unit ] ->
      Ok env
  | Ptuple patterns ->
      begin match Datatypes.desc env.data ty with
      | Ttuple types when List.length patterns = List.length types ->
          List.foldi patterns ~init:(Ok env) ~f:(fun i env pattern ->
              let* env = env in
              let _, ty = List.nth_exn types i in
              proof_pattern env pattern ty
                (R.Expr.tuple_get ~loc:(loc pattern.pat_loc) value i))
      | _ -> error pattern.pat_loc "The proof pattern does not match its input type"
      end
  | Pconstr _ | Pconst _ ->
      error pattern.pat_loc "A proof parameter needs an irrefutable pattern"

let bind_proof_pattern env pattern ty value =
  match List.find_a_dup (pat_names pattern) ~compare:String.compare with
  | Some x -> error pattern.S.pat_loc (Printf.sprintf "Duplicate proof variable %s" x)
  | None -> proof_pattern env pattern ty value

let packed_type = function
  | [] -> Predef.type_unit
  | [ ty ] -> ty
  | types -> Btype.newgenty (Ttuple (List.map types ~f:(fun ty -> (None, ty))))

let proof_binding_expected_type env pattern =
  if
    List.for_all (proof_pattern_parts pattern) ~f:(fun part ->
        match part.S.pat_desc with Pcast _ -> true | _ -> false)
  then
    let* bindings = proof_binding_types env pattern None in
    Ok (Some (packed_type (List.map bindings ~f:snd)))
  else Ok None

let packed_value ~loc:l = function
  | [] -> unit_value ~loc:l
  | [ value ] -> value
  | values -> R.Expr.tuple ~loc:l values

let unpacked_value ~loc:l types value =
  match types with
  | [] -> []
  | [ _ ] -> [ value ]
  | types -> List.mapi types ~f:(fun i _ -> R.Expr.tuple_get ~loc:l value i)

(** [let record = unfold t in ...]: unfolds [t], binding its existentials to the fields of
    the witness record [record] for [continuation], or, if its only existential is a
    logical record, [record] to that record. *)
let witness_binding :
    'a.
    ghost_rhs:bool ->
    env ->
    S.id ->
    S.term ->
    (env -> (R.Stmt.t list * 'a) State.t) ->
    (R.Stmt.t list * 'a) State.t =
 fun ~ghost_rhs env record t continuation ->
  let open State.Syntax in
  let l = loc t.term_loc in
  let names = existential_names env t in
  let* types = State.of_result (unfold_result_types env t names) in
  let* types =
    match types with
    | Some types -> State.return (List.filter_opt types)
    | None ->
        State.of_result
          (error t.term_loc "Unfolding into a witness record needs the predicate's body")
  in
  let only_record = Option.is_some (record_existential env t) in
  (* Each existential's Raven existentials, one per field of a record, with locals. *)
  let local prefix (existential, ty) =
    let* raven = State.fresh prefix in
    let+ raven_type = State.typ env.ctx ~at:t.term_loc ty in
    (existential, raven, raven_type)
  in
  let* existentials =
    State.all (List.zip_exn names types) ~f:(fun ((name : S.id), ty) ->
        let prefix =
          if only_record then record.pid_str else record.pid_str ^ "_" ^ name.pid_str
        in
        match logical_record env ty with
        | None ->
            let+ slot = local prefix (name.pid_str, ty) in
            (name, ty, `Variable slot)
        | Some (d, c, fields) ->
            let+ slots =
              State.all fields ~f:(fun (label, field_type) ->
                  let+ slot =
                    local
                      (prefix ^ "_" ^ label)
                      (existential_field name.pid_str label, field_type)
                  in
                  (label, field_type, slot))
            in
            (name, ty, `Record (d, c, slots)))
  in
  let slots =
    List.concat_map existentials ~f:(fun (_, _, binding) ->
        match binding with
        | `Variable slot -> [ slot ]
        | `Record (_, _, fields) -> List.map fields ~f:(fun (_, _, slot) -> slot))
  in
  let* unfold =
    let targets =
      List.fold slots ~init:env ~f:(fun env (_, raven, _) -> bind env raven (Raven raven))
    in
    predicate_use targets ~unfold:true t
      (List.map slots ~f:(fun (existential, raven, _) ->
           ( S.mk_id ~loc:t.term_loc raven,
             S.mk_term (Tvar (Qid (S.mk_id ~loc:t.term_loc existential))) t.term_loc )))
      R.Stmt.unfold
  in
  let var raven = R.Expr.var ~loc:l (Translate_context.name ~loc:l raven) in
  let env =
    match existentials with
    | [ (_, ty, `Record (_, _, fields)) ] when only_record ->
        {
          (bind env record.pid_str
             (State
                (List.map fields ~f:(fun (label, field_type, (_, raven, _)) ->
                     (label, (var raven, field_type))))))
          with
          var_types = (record.pid_str, ty) :: env.var_types;
        }
    | _ ->
        let value = function
          | `Variable (_, raven, _) -> var raven
          | `Record (d, c, fields) ->
              R.Expr.call ~loc:l
                (Datatypes.ctor_name ~loc:l d c)
                (List.map fields ~f:(fun (_, _, (_, raven, _)) -> var raven))
        in
        List.fold existentials
          ~init:
            (bind env record.pid_str
               (State
                  (List.map existentials ~f:(fun ((name : S.id), ty, binding) ->
                       (name.pid_str, (value binding, ty))))))
          ~f:(fun env ((name : S.id), ty, _) ->
            {
              env with
              var_types =
                (Source.record_field record.pid_str name.pid_str, ty) :: env.var_types;
            })
  in
  let+ rest, value = continuation env in
  let declarations =
    List.concat_map slots ~f:(fun (_, raven, raven_type) ->
        R.Stmt.local ~loc:l ~ghost:true ~typ:raven_type (ident ~loc:l raven))
  in
  let unfold =
    if ghost_rhs then [ R.Stmt.ghost_block ~loc:l [ unfold ] ] else [ unfold ]
  in
  (declarations @ unfold @ rest, value)

let join_proof_result_types ?expected env ~at branches =
  let open State.Syntax in
  let fallback = List.find_map branches ~f:Fn.id in
  let candidates =
    List.filter_map branches ~f:(fun branch ->
        Option.bind branch ~f:(fun types ->
            Option.map (Option.all types) ~f:(fun values ->
                let typ =
                  match values with
                  | [] -> Predef.type_unit
                  | [ typ ] -> typ
                  | types ->
                      Btype.newgenty (Ttuple (List.map types ~f:(fun typ -> (None, typ))))
                in
                (List.length values, typ))))
  in
  match candidates with
  | [] -> State.return fallback
  | (arity, _) :: _ ->
      let types = List.map candidates ~f:snd @ Option.to_list expected in
      let bound =
        List.concat_map
          (List.map env.var_types ~f:snd @ Option.to_list expected
          @ List.filter_map env.data ~f:(fun data -> data.Datatypes.variable))
          ~f:Polymorphic_functions.all_variables
      in
      let flexible =
        List.concat_map types ~f:Polymorphic_functions.all_variables
        |> List.filter ~f:(fun variable ->
            not (List.exists bound ~f:(Types.eq_type variable)))
        |> List.dedup_and_sort ~compare:(fun left right ->
            Int.compare (Types.get_id left) (Types.get_id right))
        |> List.map ~f:(fun variable -> (variable, Ctype.newvar ()))
      in
      let rec instantiate typ =
        match List.Assoc.find flexible typ ~equal:Types.eq_type with
        | Some variable -> variable
        | None -> (
            match Types.get_desc typ with
            | Tvar _ | Tunivar _ -> typ
            | desc -> Ctype.newty (Compiler_types.map_desc instantiate desc))
      in
      let types = List.map types ~f:instantiate in
      let variables =
        List.mapi types ~f:(fun i typ -> ("caravan$proof_branch$" ^ Int.to_string i, typ))
      in
      let values =
        List.map variables ~f:(fun (name, _) ->
            S.mk_term (Tvar (Qid (S.mk_id ~loc:at name))) at)
      in
      let expression =
        List.reduce_exn values ~f:(fun left right ->
            S.mk_term (Tif (S.mk_term Ttrue at, left, right)) at)
      in
      let* inferred =
        State.of_result
          (Source.infer_logical_expression
             ~type_variables:(source_type_variables env.ctx.given)
             env.ctx.given.env ~functions:[] ~variables:(variables @ env.var_types)
             expression)
      in
      if Int.equal arity 0 then State.return (Some [])
      else if Int.equal arity 1 then State.return (Some [ Some inferred ])
      else
        begin match Datatypes.desc env.data inferred with
        | Ttuple fields when Int.equal (List.length fields) arity ->
            State.return (Some (List.map fields ~f:(fun (_, typ) -> Some typ)))
        | _ -> State.of_result (error at "Proof branches return incompatible values")
        end

let rec proof_result_types ?expected env (body : S.proof_expr) =
  let open State.Syntax in
  match body.proof_desc with
  | Proof_value t
    when is_ghost_fpu t
         || Option.equal String.equal (ghost_operation t) (Some "write")
         || Option.equal String.equal (prophecy_operation t) (Some "resolve") ->
      State.return (Some [])
  | Proof_value t ->
      let+ ts = proof_value_types ?expected env t in
      Some ts
  | Proof_assert { term_desc = Tfalse; _ } -> State.return None
  | Proof_assert _ | Proof_cut _ | Proof_fold _ -> State.return (Some [])
  | Proof_unfold (_, []) -> State.return (Some [])
  | Proof_unfold (predicate, witnesses) ->
      State.of_result (unfold_result_types env predicate witnesses)
  | Proof_seq (_, body) -> proof_result_types ?expected env body
  | Proof_if (_, yes, no) ->
      let* yes = proof_result_types ?expected env yes in
      let* no = proof_result_types ?expected env no in
      join_proof_result_types ?expected env ~at:body.proof_loc [ yes; no ]
  | Proof_match (_, []) ->
      State.of_result (error body.proof_loc "A match needs at least one case")
  | Proof_match (scrutinee, cases) ->
      let* scrutinee_type = proof_value_type env scrutinee in
      let* branches =
        State.all cases ~f:(fun (p, body) ->
            let types =
              Option.value_map scrutinee_type ~default:[] ~f:(pattern_types env p)
            in
            let branch_env =
              List.fold types ~init:(spec_case_env env ~scrutinee ?scrutinee_type p)
                ~f:(fun env (x, _) -> bind env x (Raven x))
            in
            proof_result_types ?expected branch_env body)
      in
      join_proof_result_types ?expected env ~at:body.proof_loc branches
  | Proof_let (pattern, rhs, body) ->
      let* binding_expected = State.of_result (proof_binding_expected_type env pattern) in
      let* inferred = proof_result_types ?expected:binding_expected env rhs in
      let* bindings = State.of_result (proof_binding_types env pattern inferred) in
      proof_result_types ?expected (proof_typed_env env bindings) body

(** Lexical expressions assign only to fresh internal result variables. *)
let rec proof_expression env targets (body : S.proof_expr) =
  let open State.Syntax in
  let l = loc body.proof_loc in
  let target_expr target = R.Expr.var ~loc:l (name ~loc:l target.target_name) in
  let unit_statement statement =
    match targets with
    | [] -> State.return [ statement ]
    | [ target ] when is_unit target.target_type ->
        State.return
          [
            statement;
            R.Stmt.assign ~loc:l
              [ target_expr target ]
              (R.Stmt.expr_rhs (R.Expr.tuple ~loc:l []));
          ]
    | _ -> State.of_result (error body.proof_loc "This proof expression returns unit")
  in
  let check_logical ~expected value =
    State.of_result
      (Source.check_logical_expression
         ~type_variables:(source_type_variables env.ctx.given)
         env.ctx.given.env ~functions:(List.map env.funcs ~f:fst) ~variables:env.var_types
         ~expected value)
  in
  match body.proof_desc with
  | Proof_value t when Option.equal String.equal (prophecy_operation t) (Some "resolve")
    ->
      begin match snd (spine t []) with
      | [ prophecy; value ] ->
          let* () = check_logical ~expected:Predef.type_unit t in
          let* prophecy = formula env prophecy in
          let* value = formula env value in
          unit_statement (R.Prophecy.resolve ~loc:l prophecy value)
      | _ ->
          State.of_result
            (error t.term_loc
               "Ghost.Prophecy.resolve expects a prophecy and its actual value")
      end
  | Proof_value t when Option.equal String.equal (prophecy_operation t) (Some "create") ->
      begin match (snd (spine t []), targets) with
      | [ { term_desc = Ttuple []; _ } ], [ prophecy; value ] ->
          let* () =
            check_logical
              ~expected:(packed_type [ prophecy.target_type; value.target_type ])
              t
          in
          let+ typ = State.typ env.ctx ~at:t.term_loc value.target_type in
          [ R.Prophecy.create ~loc:l typ (target_expr prophecy) (target_expr value) ]
      | _ ->
          State.of_result
            (error t.term_loc
               "Bind Ghost.Prophecy.create () to a prophecy and its predicted value")
      end
  | Proof_value t when is_ghost_fpu t ->
      let* statement = ghost_fpu env t in
      unit_statement statement
  | Proof_value t when Option.equal String.equal (ghost_operation t) (Some "write") ->
      begin match snd (spine t []) with
      | [ location; value ] ->
          let* field, location =
            ghost_value_location ?expected:(term_type env value) env location
          in
          let* () = check_logical ~expected:field.field_value value in
          let* value = expected_formula env (Some field.field_value) value in
          unit_statement (R.Stmt.assign ~loc:l [ location ] (R.Stmt.expr_rhs value))
      | _ ->
          State.of_result (error t.term_loc "Ghost.write expects a location and a value")
      end
  | Proof_value t when Option.equal String.equal (ghost_operation t) (Some "read") ->
      begin match (snd (spine t []), targets) with
      | [ location ], [ target ] ->
          let* field, location =
            ghost_value_location ~expected:target.target_type env location
          in
          let+ () =
            if
              Ctype.is_equal env.ctx.given.env false [ field.field_value ]
                [ target.target_type ]
            then State.return ()
            else
              State.of_result
                (error t.term_loc "The ghost read has a different result type")
          in
          [ R.Stmt.assign ~loc:l [ target_expr target ] (R.Stmt.expr_rhs location) ]
      | _ -> State.of_result (error t.term_loc "Bind the result of Ghost.read location")
      end
  | Proof_value t when Option.equal String.equal (ghost_operation t) (Some "alloc") ->
      begin match (snd (spine t []), targets) with
      | [ initializers ], [ target ] ->
          let* owner =
            State.of_result (Source.ghost_type env.ctx.given.env ~at:t.term_loc)
          in
          let* () =
            if Ctype.is_equal env.ctx.given.env false [ owner ] [ target.target_type ]
            then State.return ()
            else State.of_result (error t.term_loc "Ghost.alloc returns Ghost.t")
          in
          let+ fields = ghost_initializers env ~owner initializers in
          [ R.Stmt.assign ~loc:l [ target_expr target ] (R.Stmt.new_rhs fields) ]
      | _ ->
          State.of_result (error t.term_loc "Bind the result of Ghost.alloc initializers")
      end
  | Proof_value t ->
      begin match proof_signature env t with
      | Some signature ->
          let expected =
            packed_type (List.map targets ~f:(fun target -> target.target_type))
          in
          let* signature = instantiate_proof_call_signature ~expected env t signature in
          let* () =
            if
              Ctype.is_equal env.ctx.given.env false
                [ packed_type signature.lemma_outputs ]
                [ packed_type (List.map targets ~f:(fun t -> t.target_type)) ]
            then State.return ()
            else
              State.of_result
                (error t.term_loc
                   "The proof expression has a different result type from its binding")
          in
          let* before, call, outputs = proof_call ~expected env t in
          let+ statements =
            if List.length outputs = List.length targets then
              if List.is_empty targets then State.return [ R.Stmt.call ~loc:l call ]
              else
                State.return
                  [
                    R.Stmt.assign ~loc:l
                      (List.map targets ~f:target_expr)
                      (R.Stmt.expr_rhs call);
                  ]
            else
              begin match targets with
              | [ target ] ->
                  let+ temporaries =
                    State.all outputs ~f:(fun ty ->
                        let* raven = State.fresh "result" in
                        let+ raven_type = State.typ env.ctx ~at:t.term_loc ty in
                        let target = { target_name = raven; target_type = ty } in
                        ( target,
                          R.Stmt.local ~loc:l ~ghost:true ~typ:raven_type
                            (ident ~loc:l raven) ))
                  in
                  let values =
                    List.map temporaries ~f:(fun (target, _) -> target_expr target)
                  in
                  let call =
                    if List.is_empty values then R.Stmt.call ~loc:l call
                    else R.Stmt.assign ~loc:l values (R.Stmt.expr_rhs call)
                  in
                  let result = R.Expr.tuple ~loc:l values in
                  List.concat_map temporaries ~f:snd
                  @ [
                      call;
                      R.Stmt.assign ~loc:l [ target_expr target ] (R.Stmt.expr_rhs result);
                    ]
              | _ ->
                  begin match outputs with
                  | [ ty ] when not (List.is_empty targets) ->
                      let* raven = State.fresh "result" in
                      let+ raven_type = State.typ env.ctx ~at:t.term_loc ty in
                      let result = R.Expr.var ~loc:l (name ~loc:l raven) in
                      let declaration =
                        R.Stmt.local ~loc:l ~ghost:true ~typ:raven_type
                          (ident ~loc:l raven)
                      in
                      let assignments =
                        List.mapi targets ~f:(fun i target ->
                            R.Stmt.assign ~loc:l
                              [ target_expr target ]
                              (R.Stmt.expr_rhs (R.Expr.tuple_get ~loc:l result i)))
                      in
                      declaration
                      @ [ R.Stmt.assign ~loc:l [ result ] (R.Stmt.expr_rhs call) ]
                      @ assignments
                  | _ ->
                      State.of_result
                        (error t.term_loc "Bind all the results of this lemma")
                  end
              end
          in
          before @ statements
      | None ->
          let values =
            match (targets, t.term_desc) with
            | [ _ ], _ -> [ t ]
            | _, Ttuple ts -> ts
            | _ -> [ t ]
          in
          if List.is_empty targets && not (List.is_empty values) then
            let* _, _ = lemma_call env t in
            State.of_result (error t.term_loc "This expression does not return unit")
          else if List.length values <> List.length targets then
            begin match values with
            | [ value ] when not (List.is_empty targets) ->
                let* () =
                  check_logical
                    ~expected:(packed_type (List.map targets ~f:(fun t -> t.target_type)))
                    value
                in
                let+ value = formula env value in
                List.mapi targets ~f:(fun i target ->
                    R.Stmt.assign ~loc:l
                      [ target_expr target ]
                      (R.Stmt.expr_rhs (R.Expr.tuple_get ~loc:l value i)))
            | _ ->
                State.of_result
                  (error t.term_loc
                     "This expression does not match the expected proof results")
            end
          else
            State.all (List.zip_exn targets values) ~f:(fun (target, value) ->
                let* () = check_logical ~expected:target.target_type value in
                let+ value = expected_formula env (Some target.target_type) value in
                R.Stmt.assign ~loc:l [ target_expr target ] (R.Stmt.expr_rhs value))
      end
  | Proof_assert t ->
      let* value = formula env t in
      let statement = R.Stmt.assert_ ~loc:l (R.Spec.make value) in
      begin match t.term_desc with
      | Tfalse -> State.return [ statement ]
      | _ -> unit_statement statement
      end
  | Proof_cut t ->
      let* statement = cut env t in
      unit_statement statement
  | Proof_fold (t, witnesses) ->
      let* statement = predicate_use env ~unfold:false t witnesses R.Stmt.fold in
      unit_statement statement
  | Proof_unfold (t, []) ->
      let* statement = predicate_use env ~unfold:true t [] R.Stmt.unfold in
      unit_statement statement
  | Proof_unfold (t, witnesses) ->
      let* _ = State.of_result (unfold_result_types env t witnesses) in
      if List.length targets <> List.length witnesses then
        State.of_result
          (error body.proof_loc "Bind every named existential returned by unfold")
      else
        let env, witnesses =
          List.fold (List.zip_exn targets witnesses) ~init:(env, [])
            ~f:(fun (env, ws) (target, existential) ->
              let id = S.mk_id ~loc:body.proof_loc target.target_name in
              let value = S.mk_term (Tvar (Qid existential)) existential.pid_loc in
              (bind env target.target_name (Raven target.target_name), (id, value) :: ws))
        in
        let+ statement =
          predicate_use env ~unfold:true t (List.rev witnesses) R.Stmt.unfold
        in
        [ statement ]
  | Proof_seq (first, rest) ->
      let* first = proof_expression env [] first in
      let+ rest = proof_expression env targets rest in
      first @ rest
  | Proof_if (condition, yes, no) ->
      let* condition = expected_formula env (Some Predef.type_bool) condition in
      let* yes = proof_expression env targets yes in
      let+ no = proof_expression env targets no in
      [ R.Stmt.if_ ~loc:l condition yes no ]
  | Proof_let (pattern, rhs, rest) ->
      proof_binding env pattern rhs (fun env -> proof_expression env targets rest)
  | Proof_match (scrutinee, cases) ->
      let* value = formula env scrutinee in
      let* scrutinee_type = proof_value_type env scrutinee in
      let rec chain = function
        | [] ->
            let+ check =
              State.check ~at:body.proof_loc "This match may not be exhaustive"
                (R.Expr.bool ~loc:l false)
            in
            [ check ]
        | (pattern, body) :: rest ->
            let* () =
              match List.find_a_dup (pat_names pattern) ~compare:String.compare with
              | None -> State.return ()
              | Some x ->
                  State.of_result
                    (error pattern.pat_loc
                       (Printf.sprintf "Duplicate proof variable %s" x))
            in
            let* condition, bindings = State.of_result (spec_pattern env pattern value) in
            let branch_env =
              List.fold bindings
                ~init:(spec_case_env env ~scrutinee ?scrutinee_type pattern)
                ~f:(fun env (x, value) -> bind env x (Value value))
            in
            let* branch = proof_expression branch_env targets body in
            begin match condition with
            | None -> State.return branch
            | Some condition when List.is_empty rest ->
                let+ check =
                  State.check ~at:pattern.pat_loc "This match may not be exhaustive"
                    condition
                in
                check :: branch
            | Some condition ->
                let+ rest = chain rest in
                [ R.Stmt.if_ ~loc:l condition branch rest ]
            end
      in
      chain cases

and proof_binding ?ghost_rhs env pattern rhs continuation =
  State.map ~f:fst
    (proof_binding_with ?ghost_rhs env pattern rhs (fun env ->
         State.map (continuation env) ~f:(fun statements -> (statements, ()))))

(** [proof_binding] with a [continuation] that also gives a value, which it gives too. *)
and proof_binding_with :
    'a.
    ?ghost_rhs:bool ->
    env ->
    S.pat ->
    S.proof_expr ->
    (env -> (R.Stmt.t list * 'a) State.t) ->
    (R.Stmt.t list * 'a) State.t =
 fun ?(ghost_rhs = false) env pattern rhs continuation ->
  match (pattern.pat_desc, rhs.S.proof_desc) with
  | Pid record, Proof_unfold (t, []) ->
      witness_binding ~ghost_rhs env record t continuation
  | _ -> proof_value_binding ~ghost_rhs env pattern rhs continuation

and proof_value_binding :
    'a.
    ghost_rhs:bool ->
    env ->
    S.pat ->
    S.proof_expr ->
    (env -> (R.Stmt.t list * 'a) State.t) ->
    (R.Stmt.t list * 'a) State.t =
 fun ~ghost_rhs env pattern rhs continuation ->
  let open State.Syntax in
  let l = loc rhs.S.proof_loc in
  let* expected = State.of_result (proof_binding_expected_type env pattern) in
  let* inferred = proof_result_types ?expected env rhs in
  let* bindings = State.of_result (proof_binding_types env pattern inferred) in
  let* declarations =
    State.all bindings ~f:(fun (id, ty) ->
        let id = Option.value id ~default:(S.mk_id ~loc:pattern.pat_loc "discard") in
        let* raven = State.fresh id.pid_str in
        let+ raven_type = State.typ env.ctx ~at:id.pid_loc ty in
        ( id,
          { target_name = raven; target_type = ty },
          R.Stmt.local ~loc:(loc id.pid_loc) ~ghost:true ~typ:raven_type
            (ident ~loc:l raven) ))
  in
  let* rhs_statements =
    proof_expression env (List.map declarations ~f:(fun (_, target, _) -> target)) rhs
  in
  let env =
    List.fold (List.zip_exn bindings declarations) ~init:env
      ~f:(fun env ((id, ty), (_, target, _)) ->
        match id with
        | None -> env
        | Some id ->
            {
              (bind env id.pid_str (Raven target.target_name)) with
              var_types = (id.pid_str, ty) :: env.var_types;
            })
  in
  let+ rest, value = continuation env in
  let rhs =
    if ghost_rhs then [ R.Stmt.ghost_block ~loc:(loc rhs.proof_loc) rhs_statements ]
    else rhs_statements
  in
  (List.concat_map declarations ~f:(fun (_, _, stmts) -> stmts) @ rhs @ rest, value)

(** [env] with the exports of earlier steps that the outline step [outline] uses. *)
let outline_env env (outline : Annotation.outline option) =
  let open State.Syntax in
  let imports = Option.value_map outline ~default:[] ~f:(fun o -> o.Annotation.imports) in
  let* exports = State.gets (fun (s : State.state) -> s.carried.outline_exports) in
  State.fold imports ~init:env ~f:(fun env (key, (pattern : S.pat)) ->
      match List.Assoc.find exports key ~equal:String.equal with
      | Some (value, ty) -> State.of_result (bind_proof_pattern env pattern ty value)
      | None ->
          State.of_result
            (error pattern.pat_loc "This export is not available at this step"))

(** [body] after the outline's pure bindings that its step uses. *)
let with_outline_lets (outline : Annotation.outline option) (body : S.proof_expr) =
  List.fold_right
    (Option.value_map outline ~default:[] ~f:(fun o -> o.Annotation.lets))
    ~init:body
    ~f:(fun (pattern, value) body ->
      { S.proof_desc = Proof_let (pattern, value, body); proof_loc = body.proof_loc })

(** Ghost annotations share the checked lemma expression language. *)
let ghost ctx ~(after : Lexing.position) ~(before : Lexing.position) =
  let open State.Syntax in
  let between (a : Annotation.t) =
    a.loc.loc_start.pos_cnum >= after.pos_cnum
    && a.loc.loc_end.pos_cnum <= before.pos_cnum
    && List.mem
         [ Annotation.Ghost; Annotation.Proof ]
         (Annotation.kind a) ~equal:Poly.equal
  in
  let+ blocks =
    State.all (List.filter ctx.given.annotations ~f:between) ~f:(fun annotation ->
        match Annotation.kind annotation with
        | Annotation.Proof ->
            let* body = State.of_result (Annotation.proof annotation) in
            let* env = scope_env ctx in
            let* env = outline_env env annotation.outline in
            let* body =
              State.of_result
                (proof_with_update_arguments env
                   ~bound:(imported_names annotation.outline)
                   (with_outline_lets annotation.outline body))
            in
            let+ statements = proof_expression env [] body in
            [ R.Stmt.ghost_block ~loc:(loc annotation.loc) statements ]
        | _ ->
            let* statements = State.of_result (Annotation.ghost_stmts annotation) in
            let* env = scope_env ctx in
            let* statements =
              State.of_result
                (Result.all
                   (List.map statements ~f:(fun statement ->
                        let term t = with_update_arguments env ~bound:[] t in
                        match statement with
                        | S.Fold t -> Result.map (term t) ~f:(fun t -> S.Fold t)
                        | Unfold t -> Result.map (term t) ~f:(fun t -> S.Unfold t)
                        | Assert t -> Result.map (term t) ~f:(fun t -> S.Assert t)
                        | Cut t -> Result.map (term t) ~f:(fun t -> S.Cut t)
                        | Ghost_call t -> Result.map (term t) ~f:(fun t -> S.Ghost_call t)
                        | Fold_with (t, ws) ->
                            Result.map (term t) ~f:(fun t -> S.Fold_with (t, ws))
                        | Unfold_with (t, ws) ->
                            Result.map (term t) ~f:(fun t -> S.Unfold_with (t, ws)))))
            in
            State.all statements ~f:(proof_statement env))
  in
  List.concat blocks

(** Free names in proof expressions, respecting lexical bindings. *)
let rec proof_names (body : S.proof_expr) =
  match body.proof_desc with
  | Proof_value t | Proof_assert t | Proof_cut t | Proof_unfold (t, _) -> term_names t
  | Proof_fold (t, witnesses) ->
      term_names t @ List.concat_map witnesses ~f:(fun (_, t) -> term_names t)
  | Proof_seq (a, b) -> proof_names a @ proof_names b
  | Proof_let (pattern, rhs, rest) ->
      proof_names rhs
      @ List.filter (proof_names rest) ~f:(fun name ->
          not (List.mem (pat_names pattern) name ~equal:String.equal))
  | Proof_if (t, a, b) -> term_names t @ proof_names a @ proof_names b
  | Proof_match (t, cases) ->
      term_names t
      @ List.concat_map cases ~f:(fun (p, body) ->
          List.filter (proof_names body) ~f:(fun name ->
              not (List.mem (pat_names p) name ~equal:String.equal)))

let rec stateful_access access_proofs (e : Typedtree.expression) =
  let key = (e.exp_loc.loc_start.pos_cnum, e.exp_loc.loc_end.pos_cnum) in
  match List.Assoc.find access_proofs key ~equal:Poly.equal with
  | None ->
      let operands =
        match e.exp_desc with
        | Texp_tuple components -> List.map components ~f:snd
        | Texp_record { fields; extended_expression = None; _ } ->
            List.filter_map (Array.to_list fields) ~f:(function
              | _, Typedtree.Overridden (_, value) -> Some value
              | _, Kept _ -> None)
        | _ -> []
      in
      Result.map
        (Result.all (List.map operands ~f:(stateful_access access_proofs)))
        ~f:(List.exists ~f:Fn.id)
  | Some annotation ->
      Result.map (Annotation.scope annotation) ~f:(fun scope ->
          Option.is_some scope.scope_state)

let atomic_argument (e : Typedtree.expression) =
  match e.exp_desc with
  | Texp_apply ({ exp_desc = Texp_ident (path, _, _); _ }, [ (_, Arg argument) ])
    when Option.is_some (atomic_name path) ->
      Some argument
  | _ -> None

(** An explicitly stateful atomic access receives the state of its direct operand. *)
let nested_stateful_atomic_argument access_proofs e =
  match atomic_argument e with
  | Some argument ->
      let* outer = stateful_access access_proofs e in
      let* inner = stateful_access access_proofs argument in
      Ok (Option.some_if (outer && inner) argument)
  | _ -> Ok None

(** An extra result pattern explicitly requests the exception outcome of a call. *)
let access_captures_outcome annotation ~outputs =
  let* scope = Annotation.scope annotation in
  let rec captures (pattern : S.pat) =
    match pattern.pat_desc with
    | Ptuple [ _; _ ] -> outputs = 0
    | Pcast (pattern, _) -> captures pattern
    | _ -> false
  in
  let rec binding (body : S.proof_expr) =
    match body.proof_desc with
    | Proof_let (pattern, { proof_desc = Proof_value term; _ }, rest) ->
        begin match spine term [] with
        | { term_desc = Tvar (Qid operation); _ }, [ _ ]
          when String.equal operation.pid_str scope.scope_operation.pid_str ->
            captures pattern
        | _ -> binding rest
        end
    | Proof_let (_, _, rest) | Proof_seq (_, rest) -> binding rest
    | Proof_value term ->
        (* A delegation commits with the outcome of the call. *)
        begin match spine term [] with
        | ( { term_desc = Tvar (Qdot (_, { pid_str = "delegate"; _ })); _ },
            [ _; { term_desc = Tvar (Qid operation); _ }; _ ] )
          when String.equal operation.pid_str scope.scope_operation.pid_str ->
            outputs = 0
        | _ -> false
        end
    | _ -> false
  in
  Ok (binding scope.scope_body)

(** [body], the proof of a step at a primitive access, with the invariants of the opens
    clause opened around it: unfolded where it first uses the unfolded state or the
    operation, under the name [current] (or, if several, the invariant's own name), and
    folded unchanged before its result, or before its first cut, which can only be made
    with the invariants closed. A proof that unfolds an invariant itself keeps it in its
    hands; one that folds it itself replaces only the unchanged fold. *)
let bracketed env ~operation (body : S.proof_expr) =
  let head (t : S.term) =
    match spine t [] with
    | { term_desc = Tvar q; _ }, _ when Option.is_none (access_method env q) ->
        Some (logical_key env q, q)
    | _ -> None
  in
  (* An instance of an invariant, rather than a namespace such as [live _]. *)
  let openable (t : S.term) =
    let _, arguments = spine t [] in
    Option.exists (head t) ~f:(fun (key, _) ->
        Option.exists
          (List.Assoc.find env.ctx.given.predicate_bodies key ~equal:String.equal)
          ~f:(fun body -> body.openable && not body.inline))
    && not
         (List.exists arguments ~f:(fun (a : S.term) ->
              match a.term_desc with
              | Tvar (Qid id) -> String.equal id.pid_str "_"
              | _ -> false))
  in
  (* The invariants that [p] unfolds, and those it folds. *)
  let rec handled (p : S.proof_expr) =
    let key t = Option.to_list (Option.map (head t) ~f:fst) in
    let both (u1, f1) (u2, f2) = (u1 @ u2, f1 @ f2) in
    match p.proof_desc with
    | Proof_unfold (t, _) -> (key t, [])
    | Proof_fold (t, _) -> ([], key t)
    | Proof_value _ | Proof_assert _ | Proof_cut _ -> ([], [])
    | Proof_let (_, a, b) | Proof_seq (a, b) | Proof_if (_, a, b) ->
        both (handled a) (handled b)
    | Proof_match (_, cases) ->
        List.fold cases ~init:([], []) ~f:(fun acc (_, p) -> both acc (handled p))
  in
  let candidates =
    List.filter_map env.ctx.given.opened ~f:(fun t ->
        if openable t then Option.map (head t) ~f:(fun h -> (t, h)) else None)
  in
  let unfolded, folded = handled body in
  let proof ~at desc = { S.proof_desc = desc; proof_loc = at } in
  let rec before_result fold (p : S.proof_expr) =
    match p.proof_desc with
    | Proof_seq ({ proof_desc = Proof_cut _; _ }, _) ->
        Some (proof ~at:p.proof_loc (Proof_seq (fold, p)))
    | Proof_let (pattern, value, rest) ->
        Option.map (before_result fold rest) ~f:(fun rest ->
            { p with proof_desc = Proof_let (pattern, value, rest) })
    | Proof_seq (first, rest) ->
        Option.map (before_result fold rest) ~f:(fun rest ->
            { p with proof_desc = Proof_seq (first, rest) })
    | Proof_value _ -> Some (proof ~at:p.proof_loc (Proof_seq (fold, p)))
    | _ -> None
  in
  let open_around body ((t : S.term), (key, q)) =
    let at = body.S.proof_loc in
    let refolded =
      if List.mem folded key ~equal:String.equal then Some body
      else before_result (proof ~at (Proof_fold (t, []))) body
    in
    match refolded with
    | None -> body
    | Some _ when List.mem unfolded key ~equal:String.equal -> body
    | Some body ->
        let name =
          match (candidates, q) with
          | [ _ ], _ -> "current"
          | _, (S.Qid id | Qdot (_, id)) -> id.pid_str
        in
        let unfold = proof ~at (Proof_unfold (t, [])) in
        let named = List.mem (proof_names body) name ~equal:String.equal in
        let opened (rest : S.proof_expr) =
          if named then
            let pattern = { S.pat_desc = Pid (S.mk_id ~loc:at name); pat_loc = at } in
            proof ~at:rest.proof_loc (Proof_let (pattern, unfold, rest))
          else proof ~at:rest.proof_loc (Proof_seq (unfold, rest))
        in
        let uses (p : S.proof_expr) =
          List.exists (proof_names p) ~f:(fun x ->
              String.equal x operation || (named && String.equal x name))
        in
        let rec place (p : S.proof_expr) =
          match p.proof_desc with
          | Proof_let (pattern, value, rest) when not (uses value) ->
              { p with proof_desc = Proof_let (pattern, value, place rest) }
          | Proof_seq (first, rest) when not (uses first) ->
              { p with proof_desc = Proof_seq (first, place rest) }
          | _ -> opened p
        in
        place body
  in
  List.fold (List.rev candidates) ~init:body ~f:open_around

(** A checked wrapper invokes the original operation once: its statements, and the value
    of the operation, which [run] gives. With [bracket], the step is at a primitive
    access, which opens the invariants of the opens clause around its proof. *)
let access_proof ctx annotation ~result_type ?(mode = S.General_scope) ?(input_types = [])
    ?(output_types = []) ?(bracket = false) run =
  let open State.Syntax in
  let* scope = State.of_result (Annotation.scope annotation) in
  let* () =
    if
      not (Poly.equal scope.scope_mode S.General_scope || Poly.equal scope.scope_mode mode)
    then
      State.of_result
        (error annotation.loc "This scope does not match the attached operation")
    else State.return ()
  in
  let export = Option.bind annotation.Annotation.outline ~f:(fun o -> o.export) in
  let stateful = Option.is_some scope.scope_state || Option.is_some export in
  let operation = scope.scope_operation
  and body = with_outline_lets annotation.outline scope.scope_body in
  let uses_operation body =
    List.mem (proof_names body) operation.pid_str ~equal:String.equal
  in
  let reject_operation visible body =
    if visible && uses_operation body then
      State.of_result
        (error body.S.proof_loc "Bind the attached operation once in an unconditional let")
    else State.return ()
  in
  let ghost_statements env body =
    let+ statements = proof_expression env [] body in
    [ R.Stmt.ghost_block ~loc:(loc body.S.proof_loc) statements ]
  in
  let finish_state env (state : S.term) =
    let* ty = proof_value_type env state in
    match ty with
    | None ->
        State.of_result
          (error state.term_loc "Add a type annotation to the output proof state")
    | Some ty ->
        let* () =
          State.of_result
            (Source.check_logical_expression
               ~type_variables:(source_type_variables env.ctx.given)
               env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
               ~variables:env.var_types ~expected:ty state)
        in
        let* value = expected_formula env (Some ty) state in
        let* raven = State.fresh "proof_state" in
        let* raven_type = State.typ ctx ~at:state.term_loc ty in
        let l = loc state.term_loc in
        let result = R.Expr.var ~loc:l (name ~loc:l raven) in
        let+ () =
          State.modify_carried (fun c ->
              match export with
              | Some (key, _) ->
                  { c with outline_exports = (key, (result, ty)) :: c.outline_exports }
              | None -> { c with proof_state = Some (result, ty) })
        in
        R.Stmt.local ~loc:l ~ghost:true ~typ:raven_type (ident ~loc:l raven)
        @ [
            R.Stmt.ghost_block ~loc:l
              [ R.Stmt.assign ~loc:l [ result ] (R.Stmt.expr_rhs value) ];
          ]
  in
  let rec after env ~operation_visible ~result_name ~result_visible body =
    let* () = reject_operation operation_visible body in
    let unchanged (t : S.term) =
      match t.term_desc with
      | Tvar (Qid id) -> result_visible && String.equal id.pid_str result_name
      | _ -> false
    in
    match body.S.proof_desc with
    | Proof_value t when (not stateful) && unchanged t -> State.return []
    | Proof_value { term_desc = Ttuple [ runtime; state ]; _ }
      when stateful && unchanged runtime ->
        finish_state env state
    | Proof_seq (first, rest) ->
        let* first = ghost_statements env first in
        let+ rest = after env ~operation_visible ~result_name ~result_visible rest in
        first @ rest
    | Proof_let (pattern, rhs, rest) ->
        proof_binding ~ghost_rhs:true env pattern rhs (fun env ->
            after env
              ~operation_visible:
                (operation_visible
                && not
                     (List.mem (pat_names pattern) operation.pid_str ~equal:String.equal)
                )
              ~result_name
              ~result_visible:
                (result_visible
                && not (List.mem (pat_names pattern) result_name ~equal:String.equal))
              rest)
    | _ ->
        State.of_result
          (error body.proof_loc
             (if Option.is_some export then
                "A scope that exports a value returns (unchanged operation result, value)"
              else if stateful then
                "A carry scope must return (unchanged operation result, carried value)"
              else
                "An access proof must return the unchanged result of the attached \
                 operation"))
  in
  let operation_argument visible body =
    match body.S.proof_desc with
    | Proof_value t when visible ->
        begin match spine t [] with
        | { term_desc = Tvar (Qid id); _ }, [ argument ]
          when String.equal id.pid_str operation.pid_str ->
            Some argument
        | _ -> None
        end
    | _ -> None
  in
  let rec runtime_binding (p : S.pat) =
    match p.pat_desc with
    | Pid id -> Some id
    | Pcast (p, _) -> runtime_binding p
    | _ -> None
  in
  let rec operation_result (p : S.pat) =
    if List.is_empty output_types then runtime_binding p
    else
      match p.pat_desc with
      | Ptuple [ runtime; _ ] -> runtime_binding runtime
      | Pcast (p, _) -> operation_result p
      | _ -> None
  in
  let rec before env visible body =
    match body.S.proof_desc with
    | Proof_let (pattern, rhs, rest) when Option.is_some (operation_argument visible rhs)
      ->
        let argument = Option.value_exn (operation_argument visible rhs) in
        let* () =
          State.of_result
            (Source.check_logical_expression
               ~type_variables:(source_type_variables env.ctx.given)
               env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
               ~variables:env.var_types ~expected:(packed_type input_types) argument)
        in
        let* argument = expected_formula env (Some (packed_type input_types)) argument in
        let arguments = unpacked_value ~loc:(loc rhs.proof_loc) input_types argument in
        let* statements, result, outputs, after_call = run arguments in
        let result_value, result_ty =
          if List.is_empty output_types then (result, result_type)
          else
            ( R.Expr.tuple ~loc:(loc rhs.proof_loc)
                [ result; packed_value ~loc:(loc rhs.proof_loc) outputs ],
              packed_type [ result_type; packed_type output_types ] )
        in
        let* raw_result = State.raw_value result in
        let* () =
          match raw_result with
          | Some raw when not (List.is_empty output_types) ->
              State.register_raw
                (R.Expr.tuple_get ~loc:(loc rhs.proof_loc) result_value 0)
                raw
          | Some _ | None -> State.return ()
        in
        let* env =
          State.of_result (bind_proof_pattern env pattern result_ty result_value)
        in
        begin match operation_result pattern with
        | None ->
            State.of_result
              (error pattern.pat_loc
                 "Bind the operation's runtime result to a variable of its original type")
        | Some id ->
            let+ rest =
              after env
                ~operation_visible:
                  (not
                     (List.mem (pat_names pattern) operation.pid_str ~equal:String.equal))
                ~result_name:id.pid_str ~result_visible:true rest
            in
            (statements @ rest @ after_call, result)
        end
    | Proof_let (pattern, rhs, rest) ->
        let* () = reject_operation visible rhs in
        proof_binding_with ~ghost_rhs:true env pattern rhs (fun env ->
            before env
              (visible
              && not (List.mem (pat_names pattern) operation.pid_str ~equal:String.equal)
              )
              rest)
    | Proof_seq (first, rest) ->
        let* () = reject_operation visible first in
        let* first = ghost_statements env first in
        let+ rest, result = before env visible rest in
        (first @ rest, result)
    | _ ->
        State.of_result
          (error body.proof_loc
             "An access proof needs one unconditional let binding of the attached \
              operation")
  in
  let* env = scope_env ctx in
  let* env = outline_env env annotation.outline in
  let* env =
    match scope.scope_state with
    | None -> State.return env
    | Some pattern ->
        let* value, ty = proof_state ~at:pattern.pat_loc in
        State.of_result (bind_proof_pattern env pattern ty value)
  in
  let visible =
    not
      (Option.exists scope.scope_state ~f:(fun p ->
           List.mem (pat_names p) operation.pid_str ~equal:String.equal))
  in
  let* body =
    State.of_result
      (delegated env ~operation:operation.pid_str
         ~outcome:(not (List.is_empty output_types))
         body)
  in
  let* body =
    State.of_result
      (proof_with_update_arguments env
         ~bound:
           (imported_names annotation.outline
           @ Option.value_map scope.scope_state ~default:[] ~f:pat_names)
         body)
  in
  let body = closed env body in
  before env visible
    (if bracket then bracketed env ~operation:operation.pid_str body else body)

let return_proof ctx annotation ~result_type ~result =
  let open State.Syntax in
  let* adapter = State.of_result (Annotation.returns annotation) in
  let* ghost_returns = State.gets (fun (s : State.state) -> s.carried.ghost_returns) in
  if List.is_empty ghost_returns then
    State.of_result
      (error annotation.Annotation.loc "Ghost.returns requires declared ghost results")
  else
    let* env = scope_env ctx in
    let* env = outline_env env annotation.outline in
    let* env =
      State.of_result (bind_proof_pattern env adapter.returns_result result_type result)
    in
    let* value, ty = proof_state ~at:adapter.returns_state.pat_loc in
    let* env = State.of_result (bind_proof_pattern env adapter.returns_state ty value) in
    let targets =
      List.map ghost_returns ~f:(fun (_, raven, ty) ->
          { target_name = raven; target_type = ty })
    in
    let* body =
      State.of_result
        (proof_with_update_arguments env
           ~bound:
             (imported_names annotation.outline
             @ S.pat_names adapter.returns_result
             @ S.pat_names adapter.returns_state)
           adapter.returns_body)
    in
    let+ statements = proof_expression env targets body in
    [ R.Stmt.ghost_block ~loc:(loc annotation.loc) statements ]
