(** Contract terms and formulas, translated to Raven expressions. *)

open Base
open Translate_context

let integer_literal ~at text =
  match Int.of_string_opt text with
  | Some value -> Ok value
  | None ->
      error at
        "This integer literal is outside the supported OCaml int range; use a \
         mathematical expression with smaller literals"

let mathematical_list_length env ~at q =
  let standard = function
    | Path.Pdot (Pident module_, "length") ->
        Ident.persistent module_ && String.equal (Ident.name module_) "Stdlib__List"
    | Pdot (Pdot (Pident module_, "List"), "length") ->
        Ident.persistent module_ && String.equal (Ident.name module_) "Stdlib"
    | _ -> false
  in
  Option.exists (Source.value_path env.ctx.given.env q) ~f:(fun path ->
      standard path
      || Option.exists
           (Result.ok (Source.normalize_value_path env.ctx.given.env ~at path))
           ~f:standard)

let expected_outputs env outputs = function
  | Some result when List.length outputs = 1 -> [ Some result ]
  | Some result ->
      begin match Datatypes.desc env.data result with
      | Ttuple fields when List.length fields = List.length outputs ->
          List.map fields ~f:(fun (_, typ) -> Some typ)
      | _ -> List.map outputs ~f:(fun _ -> None)
      end
  | None -> List.map outputs ~f:(fun _ -> None)

let infer_atomic_signature env ~at ?expected signature method_ actuals =
  match signature.au_generic with
  | None -> Ok (signature, None)
  | Some generic ->
      let* inputs, outputs =
        Report.expect ~at
          ("The signature of AU method " ^ method_)
          (atomic_inputs signature method_)
      in
      if List.length actuals <> List.length inputs then
        error at
          (Printf.sprintf "AU method %s expects %d arguments" method_ (List.length inputs))
      else
        let parameters = inputs @ outputs in
        let* generic =
          Generic_parameters.rebind ~expand:(Datatypes.expand env.data)
            ~project:(Datatypes.representation_arguments env.data)
            ~at generic parameters
        in
        let inference =
          Generic_parameters.instantiate ~environment:env.ctx.given.env
            ~opaque:(Datatypes.is_opaque env.data)
            ~expand:(Datatypes.expand env.data)
            ~project:(Datatypes.representation_arguments env.data)
            ~at generic
            (actuals @ expected_outputs env outputs expected)
        in
        let* arguments =
          match (inference, method_, expected, env.ctx.given.current_polymorphic) with
          | Ok arguments, _, _, _ -> Ok arguments
          | Error _, "bind", None, Some current
            when Option.is_none signature.au_universal
                 && String.equal current.name generic.name
                 && List.length current.scheme.variables = List.length generic.variables
            ->
              Ok current.scheme.variables
          | Error _, "bind", None, _
            when Option.equal String.equal env.ctx.given.current_procedure
                   (Some signature.au_procedure) ->
              if List.length signature.au_bind_arguments = List.length generic.variables
              then Ok signature.au_bind_arguments
              else inference
          | Error error, _, _, _ -> Error error
        in
        let* substitute =
          Report.expect ~at "A type argument for each parameter of the AU signature"
            (Datatypes.substitution generic.variables arguments)
        in
        let instantiated = map_atomic_types signature ~f:substitute in
        Ok ({ instantiated with au_generic = None }, Some (generic, arguments))

(** The OCaml type of [t], where it is known: a variable's, or a sequence's slice or
    concatenation. *)
let rec term_type env (t : S.term) =
  match (t.term_desc, spine (S.chain t) []) with
  | Tcast (_, ty), _ ->
      begin match source_type env.ctx.given ~at:t.term_loc ty with
      | Ok ty -> Some ty
      | Error _ ->
          Result.ok
            (Source.infer_logical_expression
               ~type_variables:(source_type_variables env.ctx.given)
               ~is_list:(is_list_term env) env.ctx.given.env
               ~functions:(List.map env.funcs ~f:fst)
               ~variables:(Logical_context.variables env)
               t)
      end
  | Tconst (Pconst_integer _), _ -> Some Predef.type_int
  | (Ttrue | Tfalse), _ -> Some Predef.type_bool
  | ( _,
      ( {
          term_desc =
            Tvar
              (Qid
                 {
                   pid_str =
                     ( "=" | "<>" | "==" | "!=" | "===" | "=/=" | "<" | ">" | "<=" | ">="
                     | "&&" | "||" | "/\\" | "\\/" );
                   _;
                 });
          _;
        },
        [ _; _ ] ) ) ->
      Some Predef.type_bool
  | ( _,
      ( { term_desc = Tvar (Qid { pid_str = "+" | "-" | "*" | "/" | "mod"; _ }); _ },
        [ a; b ] ) ) ->
      Option.first_some (term_type env a) (term_type env b)
  | Tcomprehension ((_, ty), _), _ ->
      Result.ok
        (source_type env.ctx.given ~at:t.term_loc
           (S.PTtyapp (Qid (S.mk_id ~loc:t.term_loc "set"), [ ty ])))
  | _, ({ term_desc = Tvar q; _ }, args) when Option.is_some (atomic_method env q) ->
      let signature, method_ = Option.value_exn (atomic_method env q) in
      Option.bind (atomic_inputs signature method_) ~f:(fun _ ->
          Option.bind
            (Result.ok
               (infer_atomic_signature env ~at:t.term_loc signature method_
                  (List.map args ~f:(term_type env))))
            ~f:(fun (signature, _) ->
              Option.bind (atomic_inputs signature method_) ~f:(fun (_, outputs) ->
                  List.hd outputs)))
  | _, ({ term_desc = Tvar q; _ }, _) when Option.is_some (logical_signature env q) ->
      let signature = Option.value_exn (logical_signature env q) in
      begin match signature.lemma_generic with
      | None -> List.hd signature.lemma_outputs
      | Some _ ->
          Result.ok
            (Source.infer_logical_expression
               ~type_variables:(source_type_variables env.ctx.given)
               ~is_list:(is_list_term env) env.ctx.given.env
               ~functions:(List.map env.funcs ~f:fst)
               ~variables:(Logical_context.variables env)
               t)
      end
  | _, ({ term_desc = Tvar q; _ }, _ :: _) when Option.is_some (collection_builtin env q)
    ->
      Result.ok
        (Source.infer_logical_expression
           ~type_variables:(source_type_variables env.ctx.given)
           ~is_list:(is_list_term env) env.ctx.given.env
           ~functions:(List.map env.funcs ~f:fst)
           ~variables:(Logical_context.variables env)
           t)
  | _, ({ term_desc = Tvar q; _ }, _ :: _) when Option.is_some (runtime_spec env q) ->
      Result.ok
        (Source.infer_logical_expression
           ~type_variables:(source_type_variables env.ctx.given)
           env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
           ~variables:(Logical_context.variables env)
           t)
  | _, ({ term_desc = Tvar (Qid { pid_str = "to_sequence"; _ }); _ }, [ _ ]) ->
      Result.ok
        (Source.infer_logical_expression
           ~type_variables:(source_type_variables env.ctx.given)
           ~is_list:(is_list_term env) env.ctx.given.env
           ~functions:(List.map env.funcs ~f:fst)
           ~variables:(Logical_context.variables env)
           t)
  | _, ({ term_desc = Tvar (Qid { pid_str = "length"; _ }); _ }, [ _ ]) ->
      Some Predef.type_int
  | ( _,
      ( {
          term_desc = Tvar (Qdot (Qid { pid_str = "List"; _ }, { pid_str = "length"; _ }));
          _;
        },
        [ _ ] ) ) ->
      Some Predef.type_int
  | Tvar (Qdot (Qid ghost, self)), _
    when String.equal ghost.pid_str "Ghost" && String.equal self.pid_str "self" ->
      Result.ok (Source.ghost_type env.ctx.given.env ~at:t.term_loc)
  | Tvar (Qid { pid_str = x; _ }), _ ->
      List.Assoc.find env.var_types x ~equal:String.equal
  | _, ({ term_desc = Tvar (Qid { pid_str = "drop" | "take"; _ }); _ }, [ _; s ]) ->
      term_type env s
  | _, ({ term_desc = Tvar (Qid { pid_str = "++" | "@"; _ }); _ }, [ a; b ]) ->
      Option.first_some (term_type env a) (term_type env b)
  | Trecord (Some base, _), _ -> term_type env base
  | Trecord (None, _), _ ->
      Result.ok
        (Source.infer_logical_expression
           ~type_variables:(source_type_variables env.ctx.given)
           env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
           ~variables:(Logical_context.variables env)
           t)
  | Tfield (base, Qid { pid_str = f; _ }), _ ->
      let state =
        match base.term_desc with
        | Tvar (Qid id) ->
            Option.bind (state_fields env id.pid_str) ~f:(fun fields ->
                Option.map (List.Assoc.find fields f ~equal:String.equal) ~f:snd)
        | _ -> None
      in
      Option.first_some state
        (Option.bind (term_type env base) ~f:(fun ty ->
             let fallback =
               match Datatypes.desc env.data ty with
               | Tconstr (p, [ elt ], _) when Path.same p Predef.path_list ->
                   if String.equal f "hd" then Some elt
                   else if String.equal f "tl" then Some ty
                   else None
               | Tconstr _ ->
                   Option.bind (Datatypes.instantiated env.data ty) ~f:(fun d ->
                       match d.ctors with
                       | [ c ] ->
                           Option.map
                             (List.Assoc.find
                                (List.zip_exn c.fields c.args)
                                f ~equal:String.equal)
                             ~f:(Datatypes.expand env.data)
                       | _ -> None)
               | _ -> None
             in
             Option.first_some (source_field_type env.ctx ty f) fallback))
  | _, ({ term_desc = Tvar (Qid { pid_str = "([])" | "last"; _ }); _ }, s :: _) ->
      (* An entry of a sequence. *)
      begin match Option.map (term_type env s) ~f:(Datatypes.desc env.data) with
      | Some (Tconstr (_, [ elt ], _)) -> Some elt
      | _ -> None
      end
  | _ -> None

and is_list_term env t =
  match Option.map (term_type env t) ~f:(Datatypes.desc env.data) with
  | Some (Tconstr (p, [ _ ], _)) -> Path.same p Predef.path_list
  | _ -> false

(** The OCaml type of the values that the location [t] holds, where it is known. *)
and location_type env (t : S.term) =
  match array_cell t with
  | Some (array, _) -> Option.bind (term_type env array) ~f:(array_element env)
  | None -> (
      match ghost_projection env t with
      | Some (field, owner) ->
          Result.ok
            (Generic_fields.specialize ~types:env.data ~environment:env.ctx.given.env
               ~at:t.term_loc ~owner:(term_type env owner) ~value:None field)
          |> Option.map ~f:(fun (_, field) -> field.Source.field_value)
      | None -> (
          match t.term_desc with
          | Tfield
              ( { term_desc = Tvar (Qid { pid_str = x; _ }); _ },
                Qid { pid_str = label; _ } ) ->
              Option.bind (List.Assoc.find env.var_types x ~equal:String.equal)
                ~f:(fun ty -> field_type env.ctx ty label)
          | Tvar (Qid { pid_str = x; _ }) ->
              Option.bind (List.Assoc.find env.var_types x ~equal:String.equal)
                ~f:(fun ty -> field_type env.ctx ty "")
          | _ -> None))

(** The array and index of [t] if it is [Array.cell a i], the location of an entry. *)
and array_cell (t : S.term) =
  match spine t [] with
  | ( {
        term_desc = Tvar (Qdot (Qid { pid_str = "Array"; _ }, { pid_str = "cell"; _ }));
        _;
      },
      [ array; index ] ) ->
      Some (array, index)
  | _ -> None

(** The entry type of the array type [t]. *)
and array_element env (t : Types.type_expr) =
  match Types.get_desc (Ctype.expand_head env.ctx.given.env t) with
  | Tconstr (path, [ element ], _) when Datatypes.is_array path -> Some element
  | _ -> None

and equality_term_type env (t : S.term) =
  match term_type env t with
  | Some ty -> Ok ty
  | None ->
      Source.infer_logical_expression
        ~type_variables:(source_type_variables env.ctx.given)
        env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
        ~variables:(Logical_context.variables env)
        t

(** Equality operands share a type, so a known operand supplies its context. *)
and equality_operand_types env a b =
  match (term_type env a, term_type env b) with
  | Some a, Some b -> Ok (a, b)
  | Some ty, None | None, Some ty -> Ok (ty, ty)
  | None, None ->
      begin match equality_term_type env a with
      | Ok ty -> Ok (ty, ty)
      | Error first ->
          begin match equality_term_type env b with
          | Ok ty -> Ok (ty, ty)
          | Error _ -> Error first
          end
      end

(** The OCaml types of the names that the pattern [p] binds, matching a value of type [t].
*)
and pattern_types env (p : S.pat) (t : Types.type_expr) : (string * Types.type_expr) list
    =
  match (p.pat_desc, Datatypes.desc env.data t) with
  | Pid id, _ -> [ (id.pid_str, t) ]
  | Pcast (p, _), _ -> pattern_types env p t
  | Ptuple ps, Ttuple ts when List.length ps = List.length ts ->
      List.concat_map (List.zip_exn ps ts) ~f:(fun (p, (_, t)) -> pattern_types env p t)
  | Pconstr (q, arg), Tconstr (path, args, _) -> begin
      let c = match q with Qid id | Qdot (_, id) -> id.pid_str in
      let arg_types =
        match (c, args) with
        | "::", [ elt ] when Path.same path Predef.path_list -> [ elt; t ]
        | "Some", [ elt ] when Path.same path Predef.path_option -> [ elt ]
        | _ ->
            begin match find_constructor ~occurrence:t env q with
            | Some (_, constructor) -> constructor.args
            | None ->
                Option.value_map (Datatypes.instantiated env.data t) ~default:[]
                  ~f:(fun data ->
                    Option.value_map
                      (List.find data.ctors ~f:(fun constructor ->
                           String.equal constructor.ocaml c))
                      ~default:[]
                      ~f:(fun constructor -> constructor.args))
            end
      in
      let arg_patterns =
        match (arg, arg_types) with
        | None, _ | _, [] -> []
        | Some p, [ _ ] -> [ p ]
        | Some { pat_desc = Ptuple ps; _ }, _ -> ps
        | Some _, _ -> []
      in
      if List.length arg_patterns <> List.length arg_types then []
      else
        List.concat_map (List.zip_exn arg_patterns arg_types) ~f:(fun (p, t) ->
            pattern_types env p t)
    end
  | _ -> []

(** The condition under which the value [v] matches the pattern [p] of a contract, [None]
    if it always does, and the names [p] binds, with their values. *)
let rec spec_pattern env (p : S.pat) (v : R.Expr.t) =
  let at = p.pat_loc in
  let l = loc at in
  let conjoin conds =
    List.reduce (List.filter_opt conds) ~f:(fun a b -> R.Expr.binary ~loc:l And a b)
  in
  let components ps values =
    let* matched = all (List.zip_exn ps values) ~f:(fun (p, v) -> spec_pattern env p v) in
    Ok (List.map matched ~f:fst, List.concat_map matched ~f:snd)
  in
  match p.pat_desc with
  | Pwild -> Ok (None, [])
  | Pid id -> Ok (None, [ (id.pid_str, v) ])
  | Pcast (p, _) -> spec_pattern env p v
  | Pconst (Pconst_integer (n, None)) ->
      let* value = integer_literal ~at n in
      Ok (Some (R.Expr.binary ~loc:l Eq v (R.Expr.int ~loc:l value)), [])
  | Pconst _ -> unsupported at "This constant"
  | Ptuple ps ->
      let* conds, binds =
        components ps (List.mapi ps ~f:(fun i _ -> R.Expr.tuple_get ~loc:l v i))
      in
      Ok (conjoin conds, binds)
  | Pconstr (Qid { pid_str = ("true" | "false") as b; _ }, None) ->
      Ok
        (Some (R.Expr.binary ~loc:l Eq v (R.Expr.bool ~loc:l (String.equal b "true"))), [])
  | Pconstr (Qid { pid_str = "()"; _ }, None) -> Ok (None, [])
  | Pconstr (q, arg) ->
      let c_name = qualid_key q in
      begin match find_constructor env q with
      | None -> error at (Printf.sprintf "Unbound constructor %s" c_name)
      | Some (_, c) ->
          let tuple (p : S.pat) =
            match p.pat_desc with Ptuple ps -> Some ps | _ -> None
          in
          let* args = ctor_args ~at (List.length c.fields) (Option.to_list arg) ~tuple in
          let is_c, fields =
            match shared_exception env.ctx c with
            (* The application's own exception, in a functor body it shares. *)
            | Some app ->
                ( shared_exception_call ~loc:l app "is" c [ v ],
                  List.mapi c.fields ~f:(fun i _ ->
                      shared_exception_call ~loc:l app
                        ("field$" ^ Int.to_string i)
                        c [ v ]) )
            | None ->
                ( R.Expr.is_ ~loc:l v (ident ~loc:l c.raven),
                  List.map c.fields ~f:(fun f ->
                      R.Expr.field ~loc:l v (qualified_name ~loc:l f)) )
          in
          let* conds, binds = components args fields in
          Ok (conjoin (Some is_c :: conds), binds)
      end

let spec_case_env env ?scrutinee ?scrutinee_type (p : S.pat) =
  let types =
    Option.value_map scrutinee_type ~default:[] ~f:(fun t -> pattern_types env p t)
  in
  let env = { env with var_types = types @ env.var_types } in
  let env =
    match (scrutinee, p.pat_desc) with
    | Some { S.term_desc = Tvar (Qid source); _ }, Pconstr (q, None) ->
        begin match find_constructor env q with
        | Some (data, ctor) when Option.is_some data.witness ->
            bind env source.pid_str
              (Value
                 (R.Expr.call ~loc:(loc p.pat_loc)
                    (Datatypes.ctor_name ~loc:(loc p.pat_loc) data ctor)
                    []))
        | _ -> env
        end
    | _ -> env
  in
  (* A case of a match on a witness refines the types it selects, and reads the
       variables of those types at the case's. *)
  let refined =
    match (scrutinee_type, p.pat_desc) with
    | Some scrutinee, Pconstr ((Qid id | Qdot (_, id)), None) ->
        Witnesses.contract_case ?universal:env.ctx.given.universal_result env.data
          ~current:env.ctx.given.current_polymorphic ~scrutinee ~var_types:env.var_types
          id.pid_str
    | _ -> None
  in
  match refined with
  | None -> env
  | Some (aliases, reads) ->
      let vars =
        List.fold reads ~init:env.vars ~f:(fun vars (x, conversion) ->
            let value =
              match List.Assoc.find vars x ~equal:String.equal with
              | Some (Raven y) ->
                  Some (R.Expr.var ~loc:(loc p.pat_loc) (name ~loc:(loc p.pat_loc) y))
              | Some (Value v) -> Some v
              | Some (State _) | None -> None
            in
            Option.value_map value ~default:vars ~f:(fun value ->
                ( x,
                  Value
                    (match conversion with
                    | Witnesses.Conversion conversion ->
                        R.Expr.call ~loc:(loc p.pat_loc)
                          (Qualified_name.raven ~loc:(loc p.pat_loc)
                             (Qualified_name.of_string conversion))
                          [ value ]
                    | Payload field ->
                        R.Expr.field ~loc:(loc p.pat_loc) value
                          (qualified_name ~loc:(loc p.pat_loc) field)) )
                :: vars))
      in
      (* A universal result read by case has no OCaml type there that the contract's
           other variables share: Raven types the payload. *)
      let var_types =
        List.map env.var_types ~f:(fun (x, t) ->
            if
              List.exists reads ~f:(fun (y, read) ->
                  String.equal x y
                  && match read with Witnesses.Payload _ -> true | Conversion _ -> false)
            then (x, Ctype.newvar ())
            else (x, Witnesses.refined_type aliases t))
      in
      {
        env with
        data = aliases @ env.data;
        vars;
        var_types;
        ctx =
          {
            env.ctx with
            given = { env.ctx.given with types = aliases @ env.ctx.given.types };
          };
      }

let generic_operands env operands =
  let rec generic typ =
    match Datatypes.desc env.data typ with
    | Tvar _ | Tunivar _ -> Option.is_some (Datatypes.find_variable env.data typ)
    | Tconstr (_, arguments, _) -> List.exists arguments ~f:generic
    | Ttuple components -> List.exists components ~f:(fun (_, typ) -> generic typ)
    | Tpoly (body, []) -> generic body
    | _ -> false
  in
  List.exists operands ~f:(fun operand ->
      Option.exists (term_type env operand) ~f:generic)

(** Generic source values carry no arithmetic or ordering operations. *)
let numeric_check env ~at operands =
  if generic_operands env operands then
    error at
      "Arithmetic and ordering are unavailable for a universally quantified source type"
  else Ok ()

(** Whether the operands [a] and [b] of the comparison [operator], at [id], have types
    that it can compare. *)
let equality_check env (id : S.id) operator a b =
  match operator with
  | "===" | "=/=" ->
      begin match (term_type env a, term_type env b) with
      | Some left, Some right
        when not
               (Ctype.is_equal env.ctx.given.env false [ left ] [ right ]
               (* As a case of a match on a witness refines them. *)
               || Polymorphic_functions.same_type ~expand:(Datatypes.expand env.data) left
                    right) ->
          let operator = S.mk_term (Tvar (Qid id)) id.pid_loc in
          let application = S.mk_term (Tapply (operator, a)) a.term_loc in
          let comparison = S.mk_term (Tapply (application, b)) id.pid_loc in
          begin match
            Source.check_logical_expression
              ~type_variables:(source_type_variables env.ctx.given)
              ~is_list:(is_list_term env) env.ctx.given.env
              ~functions:(List.map env.funcs ~f:fst)
              ~variables:(Logical_context.variables env)
              ~expected:Predef.type_bool comparison
          with
          | Ok () -> Ok ()
          | Error _ ->
              error id.pid_loc "Logical equality requires operands of the same OCaml type"
          end
      | _ -> Ok ()
      end
  | ("=" | "<>") when not (nullary_constructor a || nullary_constructor b) ->
      let* a_type, b_type = equality_operand_types env a b in
      if
        Datatypes.has_floats env.ctx.given.types a_type
        || Datatypes.has_floats env.ctx.given.types b_type
      then unsupported id.pid_loc "Structural equality on floats"
      else if
        spec_contains_runtime_refs env.ctx a_type
        || spec_contains_runtime_refs env.ctx b_type
      then
        let direct =
          Datatypes.is_heap_ref env.ctx.given.types a_type
          || Datatypes.is_heap_ref env.ctx.given.types b_type
        in
        error id.pid_loc
          (if direct then
             "Structural equality on references is unsupported; use == or != for \
              reference identity"
           else "Structural equality on values containing references is unsupported")
      else Ok ()
  | "==" | "!=" ->
      if nullary_constructor a || nullary_constructor b then Ok ()
      else
        let* a_type = equality_term_type env a in
        let* b_type = equality_term_type env b in
        if mathematical_type env.ctx a_type || mathematical_type env.ctx b_type then
          error id.pid_loc
            "Physical equality on logical values is unsupported; use = or <>"
        else if
          Datatypes.immediate env.ctx.given.types a_type
          || Datatypes.immediate env.ctx.given.types b_type
        then Ok ()
        else
          error id.pid_loc
            "Physical equality on boxed values is unsupported in specifications"
  | _ -> Ok ()

let atomic_backend_result signature =
  match signature.au_universal with
  | None -> signature.au_result
  | Some universal ->
      Ctype.newconstr
        (Path.Pident (Option.value_exn universal.au_universal_result.id))
        universal.au_result_arguments

let instantiate_atomic_signature env ~at ?expected signature method_ args =
  let open State.Syntax in
  let* signature, instance =
    State.of_result
      (infer_atomic_signature env ~at ?expected signature method_
         (List.map args ~f:(term_type env)))
  in
  let* signature =
    match instance with
    | None -> State.return signature
    | Some (_, _)
      when Option.equal (List.equal Int.equal) signature.au_argument_projection (Some [])
      ->
        State.return signature
    | Some (generic, arguments) ->
        let arguments =
          Option.value_map signature.au_argument_projection ~default:arguments
            ~f:(fun positions -> List.map positions ~f:(List.nth_exn arguments))
        in
        let+ instance =
          State.value_instance env.ctx ~at ~target:generic.name ~arguments
        in
        {
          signature with
          au_procedure =
            instance ^ "." ^ (Qualified_name.of_string signature.au_procedure).name;
        }
  in
  let* () = State.note_call env.ctx.given signature.au_procedure in
  let result = atomic_backend_result signature in
  let* () =
    State.note_families env.data
      (signature.au_token
      :: (signature.au_inputs @ [ result ] @ signature.au_ghost_outputs
        @ signature.au_implicit))
  in
  State.return signature

let instantiate_proof_signature env ~at ?expected ?term signature args =
  let open State.Syntax in
  let signature =
    {
      signature with
      lemma_raven = canonical_member env.ctx.given.shared signature.lemma_raven;
    }
  in
  match signature.lemma_generic with
  | None ->
      let+ () = State.note_call env.ctx.given signature.lemma_raven in
      signature
  | Some original ->
      let protected =
        List.find env.ctx.given.proof_support.resources ~f:(fun resource ->
            Option.exists (Generic_assets.resource_worker resource) ~f:(fun worker ->
                String.equal worker.key original.key
                && String.equal worker.name original.name)
            && Option.is_some
                 (Generic_assets.protected_carrier env.ctx.given.proof_support.resources
                    resource))
      in
      let* worker =
        match protected with
        | Some _ ->
            State.return
              {
                original with
                parameters = signature.lemma_inputs @ signature.lemma_outputs;
              }
        | None ->
            State.of_result
              (Generic_parameters.rebind ~expand:(Datatypes.expand env.data)
                 ~project:(Datatypes.representation_arguments env.data)
                 ~at original
                 (signature.lemma_inputs @ signature.lemma_outputs))
      in
      let target = Qualified_name.of_string signature.lemma_raven in
      let worker =
        if
          List.is_empty target.path
          || String.equal signature.lemma_raven
               (worker.name ^ "." ^ Generic_parameters.member worker)
        then worker
        else
          {
            worker with
            name =
              String.concat ~sep:"."
                (target.path @ [ (Qualified_name.of_string worker.name).name ]);
          }
      in
      let worker =
        { worker with name = canonical_member env.ctx.given.shared worker.name }
      in
      let supplied = List.map args ~f:(term_type env) in
      let omitted =
        List.init
          (Int.max 0 (List.length signature.lemma_inputs - List.length supplied))
          ~f:(fun _ -> None)
      in
      let infer result =
        let outputs = expected_outputs env signature.lemma_outputs result in
        let instantiate supplied =
          let inferred =
            Generic_parameters.instantiate ~environment:env.ctx.given.env
              ~opaque:(Datatypes.is_opaque env.data)
              ~expand:(Datatypes.expand env.data)
              ~project:(Datatypes.representation_arguments env.data)
              ~at worker (supplied @ outputs)
          in
          match (inferred, protected) with
          | Ok _, _ | Error _, None -> inferred
          | Error _, Some resource ->
              Generic_assets.infer_protected_arguments ~types:env.data
                ~environment:env.ctx.given.env ~at env.ctx.given.proof_support.resources
                resource
                (env.ctx.given.execution_types @ List.map env.var_types ~f:snd)
        in
        let supplied = supplied @ omitted in
        match result with
        | Some _ ->
            begin match instantiate (List.map supplied ~f:(fun _ -> None)) with
            | Ok _ as inferred -> inferred
            | Error _ -> instantiate supplied
            end
        | None -> instantiate supplied
      in
      let* arguments =
        State.of_result
          (match (infer expected, expected, term) with
          | Ok arguments, _, _ -> Ok arguments
          | Error _, None, Some term ->
              begin match
                Source.infer_logical_expression
                  ~type_variables:(source_type_variables env.ctx.given)
                  ~is_list:(is_list_term env) env.ctx.given.env
                  ~functions:(List.map env.funcs ~f:fst)
                  ~variables:(Logical_context.variables env)
                  term
              with
              | Ok result -> infer (Some result)
              | Error error -> Error error
              end
          | Error error, _, _ -> Error error)
      in
      let inputs, outputs =
        List.split_n
          (Generic_parameters.parameter_types worker arguments)
          (List.length signature.lemma_inputs)
      in
      let* raven =
        if
          String.equal
            (String.concat ~sep:"." env.ctx.given.primitive_namespace)
            worker.name
        then
          if
            List.equal (Option.equal String.equal)
              (List.mapi arguments ~f:(fun index _ ->
                   Some (worker.name ^ ".A" ^ Int.to_string index)))
              (List.map arguments ~f:(Datatypes.dictionary_name env.data))
          then State.return (worker.name ^ "." ^ Generic_parameters.member worker)
          else State.of_result (unsupported at "Polymorphic proof recursion")
        else
          let+ instance =
            State.value_instance env.ctx ~at ~target:worker.name ~arguments
          in
          instance ^ "." ^ Generic_parameters.member worker
      in
      let* () = State.note_call env.ctx.given raven in
      State.return
        {
          signature with
          lemma_raven = raven;
          lemma_generic = None;
          lemma_inputs = inputs;
          lemma_outputs = outputs;
        }

let predicate_instance env ~at ~key ~target args =
  match Generic_predicates.find ~target env.ctx.given.generic_predicates key with
  | None -> Ok None
  | Some worker ->
      let worker =
        { worker with name = canonical_member env.ctx.given.shared worker.name }
      in
      let* worker =
        match List.Assoc.find env.ctx.given.preds key ~equal:String.equal with
        | None -> Ok worker
        | Some (_, parameters) ->
            Generic_parameters.rebind ~expand:(Datatypes.expand env.data)
              ~project:(Datatypes.representation_arguments env.data)
              ~at worker parameters
      in
      let* arguments =
        Generic_predicates.instantiate ~environment:env.ctx.given.env
          ~opaque:(Datatypes.is_opaque env.data)
          ~expand:(Datatypes.expand env.data)
          ~project:(Datatypes.representation_arguments env.data)
          ~at worker
          (List.map args ~f:(term_type env))
      in
      Ok (Some (worker, arguments))

let predicate_target env ~at ~key ~target args =
  let open State.Syntax in
  let* instance = State.of_result (predicate_instance env ~at ~key ~target args) in
  match instance with
  | None -> State.return target
  | Some (worker, arguments) ->
      if
        String.equal
          (String.concat ~sep:"." env.ctx.given.primitive_namespace)
          worker.name
      then
        if
          List.equal (Option.equal String.equal)
            (List.mapi arguments ~f:(fun index _ ->
                 Some (worker.name ^ ".A" ^ Int.to_string index)))
            (List.map arguments ~f:(Datatypes.dictionary_name env.data))
        then State.return (worker.name ^ "." ^ Generic_predicates.member worker)
        else State.of_result (unsupported at "Polymorphic predicate recursion")
      else
        let+ instance = State.value_instance env.ctx ~at ~target:worker.name ~arguments in
        instance ^ "." ^ Generic_predicates.member worker

open State.Syntax

(** A generalized field is selected by its owner and stored value together. *)
let specialize_ghost_field env ~at ?expected field owner =
  let specialize value =
    Generic_fields.specialize ~types:env.data ~environment:env.ctx.given.env ~at
      ~owner:(term_type env owner) ~value field
  in
  match specialize None with
  | Ok _ as specialized -> specialized
  | Error _ -> specialize expected

let instantiate_ghost_field env ~at ?expected field owner =
  let open State.Syntax in
  let* instance, field =
    State.of_result (specialize_ghost_field env ~at ?expected field owner)
  in
  let* () = State.note_domain env.data field.Source.field_value in
  match instance with
  | None -> State.return field
  | Some (worker, arguments) ->
      let+ target = State.value_instance env.ctx ~at ~target:worker.name ~arguments in
      let backend = (Qualified_name.of_string field.field_backend).name in
      { field with field_backend = target ^ "." ^ backend; field_parameters = [] }

(** The state [s] and its field [f], with the key, if [t] is [waiting s.f key]. *)
let waiting_application (t : S.term) =
  match spine (S.chain t) [] with
  | ( { term_desc = Tvar (Qid { pid_str = "waiting"; _ }); _ },
      [ { term_desc = Tfield ({ term_desc = Tvar (Qid s); _ }, Qid field); _ }; key ] ) ->
      Some (s.pid_str, field.pid_str, key)
  | _ -> None

(** The registrations of the pending field [field] of the state bound to [s] in [env], or
    of its copies, with the maps of their keys, its entries [f#on]. *)
let pending_registrations env ~at s field =
  match state_fields env s with
  | None -> error at "waiting takes a field of the state, as s.waiting"
  | Some fields -> (
      match
        List.filter_map fields ~f:(fun (name, (registrations, _)) ->
            if String.equal name field || String.is_prefix name ~prefix:(field ^ "$") then
              Option.map
                (List.Assoc.find fields (name ^ "#on") ~equal:String.equal)
                ~f:(fun (on, _) -> (registrations, on))
            else None)
      with
      | [] -> error at "waiting takes a field of pending calls of the state, as s.waiting"
      | pendings -> Ok pendings)

(** Whether [t] matches on an exception that Caravan names by its key, as in the
    postconditions it makes for raised exceptions. *)
let atomic_completion env ~at signature method_ args values =
  let open State.Syntax in
  if
    not
      (List.mem
         [ "commit"; "committed"; "commit_raise"; "raised" ]
         method_ ~equal:String.equal)
  then State.return (values, None)
  else
    let l = loc at in
    let source_type = atomic_backend_result signature in
    let* result_type = State.typ env.ctx ~at source_type in
    let universal = signature.au_universal in
    match method_ with
    (* A raising return leaves its ghost results unspecified, as its result. *)
    | "commit_raise" | "raised" ->
        let+ ghosts =
          State.all signature.au_ghost_outputs ~f:(fun t ->
              let+ typ = State.typ env.ctx ~at t in
              Prelude.unspecified_value ~loc:l typ)
        in
        ( values @ ghosts,
          Option.some_if signature.au_returns_value
            (Prelude.unspecified_value ~loc:l result_type) )
    | "commit" | "committed" ->
        begin match universal with
        | None -> State.return (values, None)
        | Some universal ->
            let witness = List.nth_exn args (universal.au_witness_position + 1) in
            let tag =
              match witness.S.term_desc with
              | Tvar (Qid id) when is_constructor id.pid_str -> Some id.pid_str
              | Tvar (Qdot (_, id)) when is_constructor id.pid_str -> Some id.pid_str
              | Tvar (Qid id) ->
                  Option.bind (List.Assoc.find env.vars id.pid_str ~equal:String.equal)
                    ~f:(function
                    | Value value ->
                        List.find_map universal.au_universal_result.ctors
                          ~f:(fun result_ctor ->
                            let constructor = S.Qid (S.mk_id ~loc:at result_ctor.ocaml) in
                            Option.bind (find_constructor env constructor)
                              ~f:(fun (tag, ctor) ->
                                Option.some_if
                                  (R.Expr.alpha_equal value
                                     (R.Expr.call ~loc:l
                                        (Datatypes.ctor_name ~loc:l tag ctor)
                                        []))
                                  result_ctor.ocaml))
                    | Raven _ | State _ -> None)
              | _ -> None
            in
            let inputs, outputs =
              List.split_n values (List.length signature.au_inputs + 1)
            in
            begin match (tag, outputs) with
            | Some tag, result :: ghosts ->
                let* ctor =
                  State.of_result
                    (Report.expect ~at "The result case of a universal atomic update"
                       (List.find universal.au_universal_result.ctors ~f:(fun ctor ->
                            String.equal ctor.ocaml tag)))
                in
                let result =
                  R.Expr.annotated
                    (R.Expr.call ~loc:l
                       (Datatypes.ctor_name ~loc:l universal.au_universal_result ctor)
                       [ result ])
                    result_type
                in
                State.return (inputs @ (result :: ghosts), None)
            | _ ->
                begin match Datatypes.desc env.data signature.au_result with
                | Tconstr (Pident id, _, _)
                  when Option.exists universal.au_universal_result.id ~f:(Ident.same id)
                  ->
                    State.return (values, None)
                | _ ->
                    State.of_result
                      (unsupported at
                         "A universal atomic update completion without a known witness \
                          constructor")
                end
            end
        end
    | _ -> State.return (values, None)

let rec names_exception_by_key (t : S.term) =
  let rec in_pattern (p : S.pat) =
    match p.pat_desc with
    | Pconstr (Qid id, _)
      when String.is_prefix id.pid_str ~prefix:exception_constructor_prefix ->
        true
    | Pconstr (_, Some p) | Pcast (p, _) -> in_pattern p
    | Ptuple ps -> List.exists ps ~f:in_pattern
    | Pconstr (_, None) | Pwild | Pid _ | Pconst _ -> false
  in
  match t.term_desc with
  | Tmatch (scrutinee, cases) ->
      names_exception_by_key scrutinee
      || List.exists cases ~f:(fun (p, body) ->
          in_pattern p || names_exception_by_key body)
  | _ -> List.exists (subterms t) ~f:names_exception_by_key

(** The formula [t] of a contract. *)
let rec formula (env : env) (t : S.term) : R.Expr.t State.t =
  let* () =
    (* Caravan's own terms on raised exceptions name them outside OCaml's scopes. *)
    if opaque_module_types env && not (names_exception_by_key t) then
      State.of_result
        (Signature_contract.expression ~logical_types:env.data
           ~annotation:(fun ~at ~expected:_ typ ->
             Source.ocaml_type
               ~variables:(annotation_variables env.ctx.given)
               ~closed:false env.ctx.given.env ~at typ)
           ~environment:env.ctx.given.env
           ~predicates:(fun q ->
             Option.map
               (List.Assoc.find env.ctx.given.preds (logical_key env q)
                  ~equal:String.equal)
               ~f:snd)
           ~variables:(Logical_context.variables env)
           t)
    else State.return ()
  in
  let at = t.term_loc in
  let l = loc at in
  match t.term_desc with
  | Ttrue -> State.return (R.Expr.bool ~loc:l true)
  | Tfalse -> State.return (R.Expr.bool ~loc:l false)
  | Tconst (Pconst_integer (n, None)) ->
      let+ value = State.of_result (integer_literal ~at n) in
      R.Expr.int ~loc:l value
  | Tconst _ -> State.of_result (unsupported at "This constant")
  | Tvar (Qid { pid_str = x; _ }) when is_constructor x -> constructor env t []
  | Tvar (Qdot (_, id)) when is_constructor id.pid_str -> constructor env t []
  (* The executing thread, where the program tracks it; no thread otherwise, which no
     choice can name. *)
  | Tvar (Qid { pid_str; _ }) when String.equal pid_str S.execution_name ->
      begin match env.ctx.given.execution_owner with
      | Some owner when execution_enabled env.ctx.given -> State.return owner
      | Some _ | None ->
          if execution_enabled env.ctx.given then
            State.of_result
              (error at "A given predicate here needs the executing thread's context")
          else State.return (R.Expr.null ~loc:l)
      end
  | Tvar (Qdot (Qid ghost, self))
    when String.equal ghost.pid_str "Ghost" && String.equal self.pid_str "self" ->
      begin match env.ctx.given.execution_owner with
      | Some owner -> State.return owner
      | None ->
          State.of_result
            (error at "Ghost.self requires an executing procedure's context")
      end
  | Tvar q when Option.is_some (logical_signature env q) ->
      logical_application ~term:t env ~at (Option.value_exn (logical_signature env q)) []
  | Tvar (Qid { pid_str = x; _ })
    when (List.Assoc.mem env.ctx.given.proof_support.predicate_inputs x
            ~equal:String.equal
         || List.Assoc.mem env.ctx.given.preds x ~equal:String.equal)
         && not (List.Assoc.mem env.vars x ~equal:String.equal) ->
      application env t
  | Tvar (Qid { pid_str = x; _ }) ->
      begin match (List.Assoc.find env.vars x ~equal:String.equal, x) with
      | Some (Raven x), _ ->
          let value = R.Expr.var ~loc:l (name ~loc:l x) in
          let* raw = State.raw_value value in
          if Option.is_some raw then
            State.of_result
              (error at "Use Ghost.raw to refer to a speculative payload in a proof")
          else State.return value
      | Some (Value v), _ ->
          let* raw = State.raw_value v in
          if Option.is_some raw then
            State.of_result
              (error at "Use Ghost.raw to refer to a speculative payload in a proof")
          else State.return v
      | Some (State fields), _ ->
          (* A record bound by its fields is their constructor's application. *)
          begin match
            Option.bind
              (List.Assoc.find env.var_types x ~equal:String.equal)
              ~f:(logical_record env)
          with
          | Some (d, c, labels) ->
              State.return
                (R.Expr.call ~loc:l
                   (Datatypes.ctor_name ~loc:l d c)
                   (List.map labels ~f:(fun (label, _) ->
                        fst (List.Assoc.find_exn fields label ~equal:String.equal))))
          | None ->
              State.of_result
                (error at
                   (Printf.sprintf "The state %s is used by its fields, as %s.f" x x))
          end
      | None, "max_int" -> State.return (R.Expr.int ~loc:l Prelude.max_int)
      | None, "min_int" -> State.return (R.Expr.int ~loc:l Prelude.min_int)
      | None, _ -> State.of_result (error at (Printf.sprintf "Unbound name %s" x))
      end
  | Tvar q when Option.is_some (collection_builtin env q) ->
      collection_application env ~at (Option.value_exn (collection_builtin env q)) []
  | Tvar q when Option.is_some (resource_operation env q) ->
      logical_application env ~at (Option.value_exn (resource_operation env q)) []
  | Tvar (Qdot (parent, _) as q) when Option.is_some (resource_module env parent) ->
      State.of_result (error at ("Unknown proof module member " ^ qualid_key q))
  | Tvar (Qdot (Qid m, v))
    when String.equal m.pid_str "Permission"
         && List.mem [ "half"; "full" ] v.pid_str ~equal:String.equal ->
      State.return
        (R.Expr.real ~loc:l (if String.equal v.pid_str "half" then 0.5 else 1.0))
  | Tvar (Qdot _) -> State.of_result (unsupported at "A qualified name")
  | Tinfix _ -> formula env (S.chain t)
  | Tapply _ -> application env t
  | Tif (c, a, b) ->
      let* c = formula env c in
      let* a = formula env a in
      let+ b = formula env b in
      R.Expr.ite ~loc:l c a b
  | Tquant (Tforall, [ (c, Some key_type) ], [], body)
    when match spine (S.chain body) [] with
         | { term_desc = Tvar (Qid { pid_str = "->"; _ }); _ }, [ w; _ ] -> (
             match waiting_application w with
             | Some (_, _, { term_desc = Tvar (Qid k); _ }) ->
                 String.equal k.pid_str c.pid_str
             | _ -> false)
         | _ -> false ->
      (* Over the keys calls wait on: over the registrations, each at its key. *)
      let w, rest =
        match spine (S.chain body) [] with
        | _, [ w; rest ] -> (w, rest)
        | _ -> assert false
      in
      let s, field, _ = Option.value_exn (waiting_application w) in
      let* pendings = State.of_result (pending_registrations env ~at s field) in
      let* key_type =
        State.of_result (source_type env.ctx.given ~at:c.pid_loc key_type)
      in
      let hc = R.Expr.var ~loc:l (name ~loc:l "hc") in
      let+ each =
        State.all pendings ~f:(fun (registrations, on) ->
            let env =
              {
                (bind env c.pid_str (Value (R.Expr.index ~loc:l on hc))) with
                var_types = (c.pid_str, key_type) :: env.var_types;
              }
            in
            let+ rest = formula env rest in
            (* Instantiated only for registrations, not for every read of their keys. *)
            let registered = R.Expr.binary ~loc:l In hc registrations in
            R.Expr.forall ~loc:l ~triggers:[ [ registered ] ]
              [ R.Var.make ~loc:l (ident ~loc:l "hc") (R.Type.ref ~loc:l) ]
              (R.Expr.binary ~loc:l Impl registered rest))
      in
      List.reduce_exn each ~f:(R.Expr.binary ~loc:l And)
  | Tquant (q, binders, triggers, body) ->
      let variable ~at x t =
        let* ty = State.typ env.ctx ~at t in
        let l = loc at in
        let* raw =
          State.gets (fun (state : State.state) ->
              not (List.is_empty state.carried.raw_values))
        in
        let+ raven =
          if env.logical_definition || raw then State.fresh x else State.return x
        in
        (raven, t, R.Var.make ~loc:l (ident ~loc:l raven) ty)
      in
      (* A [[@ghost]] binder ranges over all values of its Raven type. *)
      let* ghosts =
        State.all binders ~f:(fun ((id : S.id), _) ->
            match List.find id.pid_attrs ~f:(fun a -> not (String.equal a "ghost")) with
            | Some a ->
                State.of_result
                  (error id.pid_loc
                     ("Only [@ghost] is supported on bound variables, not [@" ^ a ^ "]"))
            | None ->
                State.return
                  (Option.some_if
                     (List.mem id.pid_attrs "ghost" ~equal:String.equal)
                     id.pid_str))
      in
      let ghosts = List.filter_opt ghosts in
      let* bound =
        State.all binders ~f:(fun (id, ty) ->
            match ty with
            | None ->
                State.of_result
                  (error id.pid_loc "A bound variable needs a type, as in x: int")
            | Some ty -> begin
                let* t = State.of_result (source_type env.ctx.given ~at:id.pid_loc ty) in
                (* Logical records are products; mathematical universal binders need
                   no constructor or projection terms. *)
                match (q, logical_record env t) with
                | (Texists | Tforall), Some (data, _, fields)
                  when Poly.equal q Texists || data.mathematical ->
                    let+ fields =
                      State.all fields ~f:(fun (label, field_type) ->
                          let+ variable =
                            variable ~at:id.pid_loc
                              (existential_field id.pid_str label)
                              field_type
                          in
                          (label, variable))
                    in
                    (id.pid_str, t, `Record fields)
                | _ ->
                    let+ variable = variable ~at:id.pid_loc id.pid_str t in
                    (id.pid_str, t, `Variable variable)
              end)
      in
      let env =
        List.fold bound ~init:env ~f:(fun env (x, t, binding) ->
            let binding =
              match binding with
              | `Variable (raven, _, _) -> Raven raven
              | `Record fields ->
                  State
                    (List.map fields ~f:(fun (label, (raven, t, _)) ->
                         (label, (R.Expr.var ~loc:l (name ~loc:l raven), t))))
            in
            { (bind env x binding) with var_types = (x, t) :: env.var_types })
      in
      let rec mathematical_record typ =
        match Types.get_desc typ with
        | Tconstr (path, _, _) ->
            begin match Datatypes.find env.data path with
            | Some data when data.mathematical -> true
            | Some { alias = Some typ; _ } -> mathematical_record typ
            | Some _ | None -> false
            end
        | Tpoly (body, []) -> mathematical_record body
        | _ -> false
      in
      let* () =
        State.iter bound ~f:(fun (_, parent_type, binding) ->
            match binding with
            | `Variable (_, typ, _) -> State.note_domain env.data typ
            | `Record _ when mathematical_record parent_type -> State.return ()
            | `Record fields ->
                State.iter fields ~f:(fun (_, (_, typ, _)) ->
                    State.note_domain env.data typ))
      in
      let* triggers = State.all triggers ~f:(State.all ~f:(formula env)) in
      let* ranges_of_cells =
        match (q, bound) with
        | Tforall, [ (j, t, `Variable (raven, _, jvar)) ]
          when Ctype.is_equal env.ctx.given.env false [ t ] [ Predef.type_int ] ->
            array_ranges env ~at j raven jvar body
        | _ -> State.return None
      in
      let* body, cell_ranges, cell_maps =
        match ranges_of_cells with
        | None ->
            let+ body = formula env body in
            (Some body, [], [])
        | Some (rest, chunks, maps) -> State.return (rest, chunks, maps)
      in
      let+ () = State.return () in
      let conjoin = List.reduce ~f:(R.Expr.binary ~loc:l And) in
      let with_cells quantified =
        let all = Option.to_list quantified @ cell_ranges in
        let conjunction = Option.value (conjoin all) ~default:(R.Expr.bool ~loc:l true) in
        if List.is_empty cell_maps then conjunction
        else R.Expr.exists ~loc:l cell_maps conjunction
      in
      begin match body with
      | None -> with_cells None
      | Some body ->
          with_cells @@ Option.some
          @@
          let variables =
            List.concat_map bound ~f:(fun (_, _, binding) ->
                match binding with
                | `Variable v -> [ v ]
                | `Record fields -> List.map fields ~f:snd)
          in
          let vars = List.map variables ~f:(fun (_, _, v) -> v) in
          (* Flattening a mathematical record preserves its original scalar domains. *)
          let ranges =
            List.concat_map bound ~f:(fun (source, parent_type, binding) ->
                let admissible (x, typ, _) =
                  Datatypes.admissible ~loc:l env.data typ
                    (R.Expr.var ~loc:l (R.Name.make ~loc:l x))
                in
                match binding with
                | _ when List.mem ghosts source ~equal:String.equal -> []
                | `Variable variable -> Option.to_list (admissible variable)
                | `Record _ when Poly.equal q Tforall && mathematical_record parent_type
                  ->
                    []
                | `Record fields when mathematical_record parent_type ->
                    List.filter_map fields ~f:(fun (_, (x, typ, _)) ->
                        Option.map (range_spec ~loc:l typ x) ~f:(fun _ ->
                            R.Expr.call ~loc:l
                              (R.Name.make ~loc:l Prelude.in_range)
                              [ R.Expr.var ~loc:l (R.Name.make ~loc:l x) ]))
                | `Record fields ->
                    List.filter_map fields ~f:(fun (_, variable) -> admissible variable))
          in
          let guard = List.reduce ranges ~f:(fun a b -> R.Expr.binary ~loc:l And a b) in
          begin match (q, guard) with
          | Tforall, None -> R.Expr.forall ~loc:l ~triggers vars body
          | Tforall, Some g ->
              R.Expr.forall ~loc:l ~triggers vars (R.Expr.binary ~loc:l Impl g body)
          | Texists, None -> R.Expr.exists ~loc:l ~triggers vars body
          | Texists, Some g ->
              R.Expr.exists ~loc:l ~triggers vars (R.Expr.binary ~loc:l And g body)
          end
      end
  | Tcomprehension ((id, ty), body) ->
      let* ty = State.of_result (source_type env.ctx.given ~at:id.pid_loc ty) in
      let* raven_type = State.typ env.ctx ~at:id.pid_loc ty in
      let* () = State.note_domain env.data ty in
      let* raven = State.fresh id.pid_str in
      let env =
        {
          (bind env id.pid_str (Raven raven)) with
          var_types = (id.pid_str, ty) :: env.var_types;
          logical_definition = true;
        }
      in
      let+ body = formula env body in
      let body =
        match
          Datatypes.admissible ~loc:l env.data ty (R.Expr.var ~loc:l (name ~loc:l raven))
        with
        | None -> body
        | Some admissible -> R.Expr.binary ~loc:l And admissible body
      in
      R.Expr.set_compr ~loc:l (R.Var.make ~loc:l (ident ~loc:l raven) raven_type) body
  | Ttuple ts ->
      let+ ts = State.all ts ~f:(formula env) in
      R.Expr.tuple ~loc:l ts
  | Trecord (base, updates) -> record env t base updates
  | Tmatch (scrutinee, cases) ->
      let* v = formula env scrutinee in
      let* scrutinee_type =
        State.of_result (Result.map (equality_term_type env scrutinee) ~f:Option.some)
      in
      spec_match env ~at ~scrutinee ?scrutinee_type v cases
  | Tattr (_, t) -> formula env t
  | Tcast (t, ty) ->
      let* ty = State.of_result (source_type env.ctx.given ~at ty) in
      let* raven_type = State.typ env.ctx ~at ty in
      let+ value = expected_formula env (Some ty) t in
      R.Expr.annotated value raven_type
  | Tfield ({ term_desc = Trecord (base, updates); _ }, Qid field) ->
      begin match
        ( List.find updates ~f:(fun ((u : S.id), _) ->
              String.equal u.pid_str field.pid_str),
          base )
      with
      | Some (_, value), _ -> formula env value
      | None, Some base -> formula env (S.mk_term (Tfield (base, Qid field)) at)
      | None, None ->
          State.of_result
            (error at (Printf.sprintf "This record has no field %s" field.pid_str))
      end
  | Tfield ({ term_desc = Tvar (Qid { pid_str = x; _ }); _ }, Qid { pid_str = label; _ })
    when Option.is_some (state_fields env x) ->
      begin match
        List.Assoc.find (Option.value_exn (state_fields env x)) label ~equal:String.equal
      with
      | Some (v, _) -> State.return v
      | None ->
          State.of_result
            (error at (Printf.sprintf "The state %s has no field %s" x label))
      end
  | Tfield (r, Qid { pid_str = label; _ }) ->
      let reference =
        match r.term_desc with
        | Tvar (Qid { pid_str = x; _ }) ->
            (* An atomic that an immutable record holds is a value, read by Atomic.get. *)
            Option.bind (List.Assoc.find env.var_types x ~equal:String.equal) ~f:(fun t ->
                if Option.is_some (atomic_in_record env.ctx t label) then None
                else Option.map (field_type env.ctx t label) ~f:(fun _ -> x))
        | _ -> None
      in
      begin match reference with
      | Some x ->
          State.of_result
            (error at
               (Printf.sprintf "A contract reads %s.%s through own, as in own %s.%s v" x
                  label x label))
      | None ->
          let+ r = formula env r in
          R.Expr.field ~loc:l r (qualified_name ~loc:l label)
      end
  | Tfield (_, Qdot _) -> State.of_result (unsupported at "A qualified field")
  | Tlet (pattern, value, body) ->
      let* translated = formula env value in
      let* condition, bindings = State.of_result (spec_pattern env pattern translated) in
      let* () =
        match condition with
        | None -> State.return ()
        | Some _ ->
            State.of_result
              (error pattern.pat_loc "A logical let needs an irrefutable pattern")
      in
      let types =
        Option.value_map (term_type env value) ~default:[] ~f:(pattern_types env pattern)
      in
      let env = { env with var_types = types @ env.var_types } in
      formula
        (List.fold bindings ~init:env ~f:(fun env (id, v) -> bind env id (Value v)))
        body
  | Told _ -> State.of_result (unsupported at "This formula")

(** The formula [t], a sequence if it is a list literal and [expected] is a sequence type,
    as [[]] in [queue q []]. *)
and collection_application ?expected env ~at (module_name, function_name) args =
  let l = loc at in
  let* args =
    match expected with
    | None -> State.all args ~f:(fun t -> formula env t)
    | Some expected ->
        let callee =
          S.mk_term
            (Tvar
               (Qdot (Qid (S.mk_id ~loc:at module_name), S.mk_id ~loc:at function_name)))
            at
        in
        let term =
          List.fold args ~init:callee ~f:(fun callee argument ->
              S.mk_term (Tapply (callee, argument)) at)
        in
        let* typed =
          State.of_result
            (Source.typed_logical_expression ~expected
               ~type_variables:(source_type_variables env.ctx.given)
               ~is_list:(is_list_term env) env.ctx.given.env
               ~functions:(List.map env.funcs ~f:fst)
               ~variables:(Logical_context.variables env)
               term)
        in
        let rec arguments (expression : Typedtree.expression) =
          match expression.exp_desc with
          | Texp_apply (callee, actuals) ->
              arguments callee
              @ List.filter_map actuals ~f:(function
                | _, Arg expression -> Some expression.exp_type
                | _, Omitted _ -> None)
          | _ -> []
        in
        let types = arguments typed in
        if List.length types <> List.length args then
          State.of_result
            (error at "This logical collection application has unexpected arguments")
        else
          State.all (List.zip_exn types args) ~f:(fun (typ, argument) ->
              expected_formula env (Some typ) argument)
  in
  match (module_name, function_name, args) with
  | ("Finset" | "Set"), "empty", [] -> State.return (R.Expr.set ~loc:l [])
  | ("Finset" | "Set"), "singleton", [ x ] -> State.return (R.Expr.set ~loc:l [ x ])
  | ("Finset" | "Set"), "mem", [ x; s ] -> State.return (R.Expr.binary ~loc:l In x s)
  | ("Finset" | "Set"), "union", [ a; b ] -> State.return (R.Expr.binary ~loc:l Union a b)
  | ("Finset" | "Set"), "inter", [ a; b ] -> State.return (R.Expr.binary ~loc:l Inter a b)
  | ("Finset" | "Set"), "diff", [ a; b ] -> State.return (R.Expr.binary ~loc:l Diff a b)
  | ("Finset" | "Set"), "subset", [ a; b ] ->
      State.return (R.Expr.binary ~loc:l Subseteq a b)
  | "Finset", "choose", [ s ] ->
      State.return (R.Expr.call ~loc:l (name ~loc:l "choose") [ s ])
  | "Map", "const", [ v ] -> State.return (R.Expr.map_literal ~loc:l [] v)
  | "Map", "get", [ m; k ] -> State.return (R.Expr.index ~loc:l m k)
  | "Map", "set", [ m; k; v ] -> State.return (R.Expr.update ~loc:l m k v)
  | _ ->
      State.of_result
        (error at
           (Printf.sprintf "Unknown logical collection operation or wrong arity: %s.%s"
              module_name function_name))

(** For [forall j. g(j) -> ... && own (Array.cell a j) e(j) && ...] with [a] and the
    fraction independent of [j], the ownership of each array as one range of its entries,
    [own(a.entries, {j :: g(j) ? chunk(e(j), q) : id})], and the formula of the other
    conjuncts if any. A conjunct [exists b. own (Array.cell a j) b && p(b)] reads [b] as
    [m[j]] for a map [m] of the existentials returned. *)
and array_ranges env ~at (j : string) (raven : string) (jvar : R.Var.t) (body : S.term) =
  let l = loc at in
  let rec guards (t : S.term) =
    match spine (S.chain t) [] with
    | { term_desc = Tvar (Qid { pid_str = "->"; _ }); _ }, [ g; rest ] ->
        let gs, conclusion = guards rest in
        (g :: gs, conclusion)
    | _ -> ([], t)
  in
  let independent (t : S.term) = not (List.mem (term_names t) j ~equal:String.equal) in
  let cell (t : S.term) =
    match spine (S.chain t) [] with
    | ( { term_desc = Tvar (Qid { pid_str = "own"; _ }); _ },
        (location :: value :: ([] | [ _ ]) as args) ) ->
        begin match array_cell location with
        | Some (array, { S.term_desc = Tvar (Qid index); _ })
          when String.equal index.pid_str j && independent array
               && List.for_all (List.drop args 2) ~f:independent ->
            Some (array, value, List.nth args 2)
        | _ -> None
        end
    | _ -> None
  in
  let gs, conclusion = guards body in
  let classified =
    List.map (conjuncts conclusion) ~f:(fun t ->
        match (cell t, t.term_desc) with
        | Some c, _ -> `Cell c
        | None, Tquant (Texists, [ (b, Some ty) ], [], inner) -> begin
            let parts = conjuncts inner in
            match
              List.partition_tf parts ~f:(fun p ->
                  match cell p with
                  | Some (_, { S.term_desc = Tvar (Qid v); _ }, _) ->
                      String.equal v.pid_str b.pid_str
                  | _ -> false)
            with
            | [ owned ], others ->
                begin match cell owned with
                | Some (array, _, fraction) ->
                    `Existential (b, ty, array, fraction, others)
                | None -> `Other t
                end
            | _ -> `Other t
          end
        | None, _ -> `Other t)
  in
  if
    not
      (List.exists classified ~f:(function
        | `Cell _ | `Existential _ -> true
        | `Other _ -> false))
  then State.return None
  else
    let* guard = State.all gs ~f:(formula env) in
    let guard =
      Option.value
        (List.reduce guard ~f:(R.Expr.binary ~loc:l And))
        ~default:(R.Expr.bool ~loc:l true)
    in
    let range env array value fraction =
      let* element =
        State.of_result
          (Report.expect ~at "The array whose cells these are"
             (Option.bind (term_type env array) ~f:(array_element env)))
      in
      let* entries = State.cell_field env.ctx.given ~at element Prelude.array_entries in
      let* chunk =
        State.cell_field env.ctx.given ~at element (Prelude.array_entry_ra ^ ".frac_chunk")
      in
      let* none =
        State.cell_field env.ctx.given ~at element (Prelude.array_entry_ra ^ ".id")
      in
      let* a = formula env array in
      let* q =
        match fraction with
        | Some q -> formula env q
        | None -> State.return (R.Expr.real ~loc:l 1.0)
      in
      let+ v = value env in
      R.Expr.own ~loc:l
        [
          R.Expr.field ~loc:l a (qualified_name ~loc:l entries);
          R.Expr.compr ~loc:l jvar
            (R.Expr.ite ~loc:l guard
               (R.Expr.call ~loc:l (qualified_name ~loc:l chunk) [ v; q ])
               (R.Expr.var ~loc:l (qualified_name ~loc:l none)));
        ]
    in
    let* pieces =
      State.all classified ~f:(function
        | `Cell (array, value, fraction) ->
            let+ chunk = range env array (fun env -> formula env value) fraction in
            ([ chunk ], [], [])
        | `Other t -> State.return ([], [ (env, t) ], [])
        | `Existential (b, ty, array, fraction, others) ->
            let* t = State.of_result (source_type env.ctx.given ~at:b.pid_loc ty) in
            let* entry_type = State.typ env.ctx ~at:b.pid_loc t in
            let* m = State.fresh (b.pid_str ^ "s") in
            let mvar =
              R.Var.make ~loc:l (ident ~loc:l m)
                (R.Type.map ~loc:l (R.Type.int ~loc:l) entry_type)
            in
            let entry =
              R.Expr.index ~loc:l
                (R.Expr.var ~loc:l (name ~loc:l m))
                (R.Expr.var ~loc:l (name ~loc:l raven))
            in
            let inner =
              {
                (bind env b.pid_str (Value entry)) with
                var_types = (b.pid_str, t) :: env.var_types;
              }
            in
            let+ chunk = range inner array (fun _ -> State.return entry) fraction in
            ([ chunk ], List.map others ~f:(fun o -> (inner, o)), [ mvar ]))
    in
    let chunks = List.concat_map pieces ~f:(fun (c, _, _) -> c) in
    let maps = List.concat_map pieces ~f:(fun (_, _, m) -> m) in
    let* rest =
      State.all
        (List.concat_map pieces ~f:(fun (_, r, _) -> r))
        ~f:(fun (env, t) -> formula env t)
    in
    let rest =
      Option.map
        (List.reduce rest ~f:(R.Expr.binary ~loc:l And))
        ~f:(fun rest -> R.Expr.binary ~loc:l Impl guard rest)
    in
    State.return (Some (rest, chunks, maps))

and expected_formula env (expected : Types.type_expr option) (t : S.term) =
  let* () =
    match expected with
    | Some expected when opaque_module_types env ->
        State.of_result
          (Signature_contract.terms ~expected ~logical_types:env.data
             ~annotation:(fun ~at ~expected typ ->
               source_type ?expected env.ctx.given ~at typ)
             ~predicates:(fun q ->
               Option.map
                 (List.Assoc.find env.ctx.given.preds (logical_key env q)
                    ~equal:String.equal)
                 ~f:snd)
             ~environment:env.ctx.given.env
             ~variables:(Logical_context.variables env)
             [ t ])
    | Some _ | None -> State.return ()
  in
  let literal = list_literal in
  let is_sequence ty =
    match Datatypes.desc env.data ty with
    | Tconstr (p, [ _ ], _) ->
        Option.exists (Datatypes.find env.data p) ~f:Datatypes.is_sequence
    | _ -> false
  in
  match (expected, literal t) with
  | Some expected, _ when match t.term_desc with Ttuple _ -> true | _ -> false ->
      begin match (t.term_desc, Datatypes.desc env.data expected) with
      | Ttuple values, Ttuple types when List.length values = List.length types ->
          let* values =
            State.all (List.zip_exn values types) ~f:(fun (value, (_, typ)) ->
                expected_formula env (Some typ) value)
          in
          let+ typ = State.typ env.ctx ~at:t.term_loc expected in
          R.Expr.annotated (R.Expr.tuple ~loc:(loc t.term_loc) values) typ
      | _ -> formula env t
      end
  | Some _, _
    when match t.term_desc with
         | Tfield ({ term_desc = Trecord _; _ }, Qid _) -> true
         | _ -> false ->
      begin match t.term_desc with
      | Tfield ({ term_desc = Trecord (base, updates); _ }, Qid field) ->
          begin match
            List.find updates ~f:(fun ((id : S.id), _) ->
                String.equal id.pid_str field.pid_str)
          with
          | Some (_, value) -> expected_formula env expected value
          | None ->
              begin match base with
              | Some base ->
                  expected_formula env expected
                    (S.mk_term (Tfield (base, Qid field)) t.term_loc)
              | None -> formula env t
              end
          end
      | _ -> formula env t
      end
  | Some expected, _ when match t.term_desc with Tcast _ -> true | _ -> false ->
      begin match t.term_desc with
      | Tcast (value, annotation) ->
          let* typ =
            State.of_result
              (source_type ~expected env.ctx.given ~at:t.term_loc annotation)
          in
          let* raven_type = State.typ env.ctx ~at:t.term_loc typ in
          let+ value = expected_formula env (Some typ) value in
          R.Expr.annotated value raven_type
      | _ -> formula env t
      end
  | Some ty, Some elements when is_sequence ty ->
      let+ elements = State.all elements ~f:(formula env) in
      R.Expr.seq ~loc:(loc t.term_loc) elements
  | Some expected, _
    when begin match fst (spine t []) with
         | { term_desc = Tvar q; _ } -> Option.is_some (collection_builtin env q)
         | _ -> false
         end ->
      let head, args = spine t [] in
      begin match head.term_desc with
      | Tvar q ->
          collection_application ~expected env ~at:t.term_loc
            (Option.value_exn (collection_builtin env q))
            args
      | _ -> formula env t
      end
  | Some expected, _
    when begin match fst (spine t []) with
         | { term_desc = Tvar q; _ } ->
             Option.exists (logical_signature env q) ~f:(fun signature ->
                 Option.is_some signature.lemma_generic)
         | _ -> false
         end ->
      let head, args = spine t [] in
      begin match head.term_desc with
      | Tvar q ->
          logical_application ~expected ~term:t env ~at:t.term_loc
            (Option.value_exn (logical_signature env q))
            args
      | _ -> formula env t
      end
  | Some expected, _
    when Option.is_some (logical_record env expected)
         && match t.term_desc with Trecord _ -> true | _ -> false ->
      begin match t.term_desc with
      | Trecord (base, updates) -> record ~expected env t base updates
      | _ -> formula env t
      end
  | Some expected, _
    when begin match fst (spine t []) with
         | { term_desc = Tvar q; _ } ->
             Option.exists (find_constructor env q) ~f:(fun (data, _) ->
                 not (List.is_empty data.parameters))
         | _ -> false
         end ->
      constructor ~expected env t (snd (spine t []))
  | Some expected, _
    when match spine t [] with
         | { term_desc = Tvar (Qid { pid_str = "to_sequence"; _ }); _ }, _ ->
             (not (List.Assoc.mem env.funcs "to_sequence" ~equal:String.equal))
             && not (List.Assoc.mem env.vars "to_sequence" ~equal:String.equal)
         | _ -> false ->
      let* () =
        State.of_result
          (Source.check_logical_expression
             ~type_variables:(source_type_variables env.ctx.given)
             ~is_list:(is_list_term env) env.ctx.given.env
             ~functions:(List.map env.funcs ~f:fst)
             ~variables:(Logical_context.variables env)
             ~expected t)
      in
      let* value = formula env t in
      let+ ty = State.typ env.ctx ~at:t.term_loc expected in
      R.Expr.annotated value ty
  | _ -> formula env t

(** The application [t] of an operator or a constructor. *)
and application env (t : S.term) =
  let at = t.term_loc in
  let l = loc at in
  let head, args = spine t [] in
  let field_method =
    match head.term_desc with Tvar q -> access_method env q | _ -> None
  in
  match (head.term_desc, args) with
  | Tvar (Qid id), _ when List.Assoc.mem env.vars id.pid_str ~equal:String.equal ->
      State.of_result
        (error head.term_loc "A local proof value cannot be called as a logical function")
  | _, [ prophecy; value ]
    when Option.equal String.equal (prophecy_operation t) (Some "owns") ->
      let* () =
        State.of_result
          (Source.check_logical_expression
             ~type_variables:(source_type_variables env.ctx.given)
             env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
             ~variables:(Logical_context.variables env)
             ~expected:Predef.type_bool t)
      in
      let* prophecy = formula env prophecy in
      let+ value = formula env value in
      R.Prophecy.owns ~loc:l prophecy value
  | Tvar (Qdot (Qid m, v)), [ share ]
    when String.equal m.pid_str "Permission" && String.equal v.pid_str "halve" ->
      let+ share = formula env share in
      R.Expr.binary ~loc:l Div share (R.Expr.real ~loc:l 2.0)
  | Tvar (Qdot (Qid ghost, method_)), [ argument ]
    when String.equal ghost.pid_str "Ghost" && String.equal method_.pid_str "raw" ->
      let* value =
        match argument.term_desc with
        | Tvar (Qid id) ->
            begin match List.Assoc.find env.vars id.pid_str ~equal:String.equal with
            | Some (Raven x) -> State.return (R.Expr.var ~loc:l (name ~loc:l x))
            | Some (Value value) -> State.return value
            | Some (State _) | None -> formula env argument
            end
        | _ -> formula env argument
      in
      let* raw = State.raw_value value in
      begin match raw with
      | Some raw -> State.return raw
      | None ->
          let* payload =
            term_type env argument |> fun typ ->
            State.of_result (Report.expect ~at "The payload type of Ghost.raw" typ)
          in
          State.raw_inject env.ctx.given ~at ~elt:payload value
      end
  | Tvar (Qdot (Qid ghost, method_)), [ owner; lower ]
    when String.equal ghost.pid_str "Ghost" && String.equal method_.pid_str "seen" ->
      let* () =
        State.of_result
          (Source.check_logical_expression
             ~type_variables:(source_type_variables env.ctx.given)
             env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
             ~variables:(Logical_context.variables env)
             ~expected:Predef.type_bool t)
      in
      let* owner = formula env owner in
      let+ lower = formula env lower in
      Visibility_contract.seen ~loc:l ~module_name:Execution_contract.module_name owner
        lower
  | Tvar (Qdot (Qid ghost, method_)), [ source; target ]
    when String.equal ghost.pid_str "Ghost" && String.equal method_.pid_str "handoff" ->
      let* typ = State.of_result (Source.ghost_type env.ctx.given.env ~at) in
      let* values = typed_arguments env ~at [ typ; typ ] [ source; target ] in
      begin match values with
      | [ source; target ] ->
          State.return (Execution_contract.visibility_handoff ~loc:l source target)
      | _ -> State.of_result (error at "A handoff needs two execution owners")
      end
  | Tvar q, [ source_owner; held ]
    when Source.is_mutex_context
           ?trusted:env.ctx.given.proof_support.execution_context_path env.ctx.given.env q
    ->
      begin match env.ctx.given.execution_owner with
      | None ->
          State.of_result
            (error at "Mutex context is available only in executable function proofs")
      | Some owner ->
          let* signature =
            State.of_result
              (Report.expect ~at "The Mutex context signature" (logical_signature env q))
          in
          let* values =
            typed_arguments env ~at signature.lemma_inputs [ source_owner; held ]
          in
          let* source_owner, held =
            match values with
            | [ owner; held ] -> State.return (owner, held)
            | _ ->
                State.of_result
                  (error at "The Mutex context signature needs two arguments")
          in
          let actual = owner in
          let* resource =
            if env.ctx.given.execution_contract then
              match env.ctx.given.execution_entry_held with
              | None -> State.of_result (error at "Missing native entry context")
              | Some entry -> State.return (R.Expr.binary ~loc:l Eq held entry)
            else State.return (Mutex_contract.execution_context ~loc:l actual held)
          in
          State.return
            (R.Expr.binary ~loc:l And
               (R.Expr.binary ~loc:l Eq source_owner actual)
               resource)
      end
  | Tvar q, _
    when Source.is_mutex_context
           ?trusted:env.ctx.given.proof_support.execution_context_path env.ctx.given.env q
    ->
      State.of_result
        (error at "Ghost.Mutex.context expects an owner and a held-lock set")
  | Tvar _, args
    when Option.exists field_method ~f:(fun (field, _) ->
             Poly.equal field.Access_fields.kind S.Relaxed) ->
      let field, method_ = Option.value_exn field_method in
      let reference name_ =
        ( R.Var.make ~loc:l (ident ~loc:l name_) (R.Type.ref ~loc:l),
          R.Expr.var ~loc:l (name ~loc:l name_) )
      in
      let state ?executing owner current entries published =
        let* family, receiver, selected = field_selection env field t owner in
        let* current = formula env current in
        let* entries = formula env entries in
        let event_var, event = reference "caravan$relaxed_event" in
        let cut_var, cut = reference "caravan$relaxed_cut" in
        let* bound, published, shared =
          match published with
          | Some published ->
              let+ published = formula env published in
              ([ event_var; cut_var ], published, true)
          | None ->
              let published_name = "caravan$relaxed_published" in
              let published_type =
                R.Type.set ~loc:l
                  (R.Type.named ~loc:l (qualified_name ~loc:l (family ^ ".Entry")) [])
              in
              let published = R.Expr.var ~loc:l (name ~loc:l published_name) in
              State.return
                ( [
                    event_var;
                    R.Var.make ~loc:l (ident ~loc:l published_name) published_type;
                    cut_var;
                  ],
                  published,
                  false )
        in
        let* executing =
          match executing with
          | None -> State.return None
          | Some executing ->
              let+ executing = formula env executing in
              Some executing
        in
        let private_bound, private_owner =
          match executing with
          | Some executing ->
              ([], R.Expr.tuple ~loc:l [ R.Expr.bool ~loc:l true; executing ])
          | None ->
              let private_name = "caravan$relaxed_private_owner" in
              ( [
                  R.Var.make ~loc:l (ident ~loc:l private_name)
                    (R.Type.tuple ~loc:l [ R.Type.bool ~loc:l; R.Type.ref ~loc:l ]);
                ],
                R.Expr.var ~loc:l (name ~loc:l private_name) )
        in
        let bound = bound @ private_bound in
        let state =
          R.Expr.call ~loc:l
            (qualified_name ~loc:l (family ^ ".state"))
            [ receiver; current; event; entries; published; cut; private_owner ]
        in
        let body =
          if shared then
            R.Expr.binary ~loc:l And
              (R.Expr.binary ~loc:l Neq cut (R.Expr.null ~loc:l))
              state
          else state
        in
        let body =
          match executing with
          | None -> body
          | Some executing ->
              R.Expr.binary ~loc:l And body
                (R.Expr.binary ~loc:l And
                   (R.Expr.binary ~loc:l Eq cut (R.Expr.null ~loc:l))
                   (Visibility_contract.seen ~loc:l
                      ~module_name:Execution_contract.module_name executing
                      (R.Expr.set ~loc:l [ event ])))
        in
        State.return (R.Expr.binary ~loc:l And selected (R.Expr.exists ~loc:l bound body))
      in
      let publication ?executing ?covered owner =
        let* family, receiver, selected = field_selection env field t owner in
        let cut_var, cut = reference "caravan$relaxed_cut" in
        let published =
          R.Expr.call ~loc:l
            (qualified_name ~loc:l (family ^ ".published"))
            [ receiver; cut ]
        in
        let+ body =
          match (executing, covered) with
          | Some executing, _ ->
              let+ executing = formula env executing in
              R.Expr.binary ~loc:l And published
                (Visibility_contract.seen ~loc:l
                   ~module_name:Execution_contract.module_name executing
                   (R.Expr.set ~loc:l [ cut ]))
          | None, Some lower ->
              let+ lower = formula env lower in
              R.Expr.binary ~loc:l And published (R.Expr.binary ~loc:l In cut lower)
          | None, None -> State.return published
        in
        R.Expr.binary ~loc:l And selected (R.Expr.exists ~loc:l [ cut_var ] body)
      in
      begin match (method_, args) with
      | "state", [ owner; current; entries ] -> state owner current entries None
      | "private_state", [ executing; owner; current; entries ] ->
          state ~executing owner current entries None
      | "shared_state", [ owner; current; entries; published ] ->
          state owner current entries (Some published)
      | "published", [ owner ] -> publication owner
      | "visible", [ executing; owner ] -> publication ~executing owner
      | "covered", [ lower; owner ] -> publication ~covered:lower owner
      | "observed", [ owner; event; value ] ->
          let* family, receiver, selected = field_selection env field t owner in
          let* event = formula env event in
          let+ value = formula env value in
          R.Expr.binary ~loc:l And selected
            (R.Expr.call ~loc:l
               (qualified_name ~loc:l (family ^ ".observed"))
               [ receiver; event; value ])
      | ( ( "snapshot" | "observe" | "reconcile" | "duplicate" | "publish" | "release"
          | "acquire" | "adopt" | "transfer" ),
          _ ) ->
          State.of_result
            (error at "Relaxed journal operations are only allowed as proof steps")
      | _ -> State.of_result (error at "Incorrect arguments for a Relaxed field resource")
      end
  | Tvar _, args when Option.is_some field_method ->
      let field, method_ = Option.value_exn field_method in
      let resource ?executing ?covered owner value =
        let* family, receiver, selected = frozen_selection env field t owner in
        let* value = formula env value in
        let cut_name = "caravan$frozen_cut" in
        let cut = R.Expr.var ~loc:l (name ~loc:l cut_name) in
        let frozen =
          R.Expr.call ~loc:l
            (qualified_name ~loc:l (family ^ ".frozen"))
            [ receiver; value; cut ]
        in
        let+ body =
          match (executing, covered) with
          | None, None -> State.return frozen
          | None, Some view ->
              let+ view = formula env view in
              R.Expr.binary ~loc:l And frozen (R.Expr.binary ~loc:l In cut view)
          | Some executing, _ ->
              let+ owner = formula env executing in
              R.Expr.binary ~loc:l And frozen
                (Visibility_contract.seen ~loc:l
                   ~module_name:Execution_contract.module_name owner
                   (R.Expr.set ~loc:l [ cut ]))
        in
        R.Expr.binary ~loc:l And selected
          (R.Expr.exists ~loc:l
             [ R.Var.make ~loc:l (ident ~loc:l cut_name) (R.Type.ref ~loc:l) ]
             body)
      in
      begin match (method_, args) with
      | "private_state", [ executing; owner; value; event ] ->
          let* family, receiver, selected = field_selection env field t owner in
          let* executing = formula env executing in
          let* value = formula env value in
          let+ event = formula env event in
          R.Expr.binary ~loc:l And selected
            (R.Expr.call ~loc:l
               (qualified_name ~loc:l (family ^ ".ownership"))
               [ receiver; value; R.Expr.real ~loc:l 1.; executing; event ])
      | "frozen", [ owner; value ] -> resource owner value
      | "visible", [ executing; owner; value ] -> resource ~executing owner value
      | "covered", [ view; owner; value ] -> resource ~covered:view owner value
      | ( ( "freeze" | "release" | "release_private" | "observe" | "snapshot" | "split"
          | "adopt" | "transfer" ),
          _ ) ->
          State.of_result
            (error at "Field visibility operations are only allowed as proof steps")
      | _ -> State.of_result (error at "Incorrect arguments for a Frozen field resource")
      end
  | Tvar q, args when Option.is_some (atomic_method env q) ->
      let signature, method_ = Option.value_exn (atomic_method env q) in
      begin match (method_, atomic_inputs signature method_) with
      | ("pending" | "committed" | "raised"), Some _ ->
          let* signature = instantiate_atomic_signature env ~at signature method_ args in
          let* inputs, _ =
            State.of_result
              (Report.expect ~at
                 ("The signature of AU method " ^ method_)
                 (atomic_inputs signature method_))
          in
          let* values = typed_arguments env ~at inputs args in
          let* raising =
            if signature.au_raises then
              let+ typ = State.typ env.ctx ~at outcome_type in
              Some typ
            else State.return None
          in
          let* values, raised_result =
            atomic_completion env ~at signature method_ args values
          in
          let* passed = State.of_result (passed_arguments env ~at signature) in
          let values =
            atomic_arguments ~loc:l ?raising ?raised_result ~passed signature method_
              values
          in
          let procedure = qualified_name ~loc:l signature.au_procedure in
          let result =
            if String.equal method_ "pending" then R.Expr.au ~loc:l procedure values
            else R.Expr.au_commit ~loc:l procedure values
          in
          State.return result
      | _ ->
          State.of_result
            (error at "An AU operation is only allowed in a proof expression")
      end
  | Tvar (Qid id), args
    when Option.exists env.ctx.given.current_polymorphic ~f:(fun worker ->
             List.exists worker.given_predicates ~f:(fun g ->
                 String.equal g.S.given_name.pid_str id.pid_str
                 && List.length g.given_params = List.length args)) ->
      (* In its proof, the function's own given predicate takes its environments, as in
         its contract. *)
      let worker = Option.value_exn env.ctx.given.current_polymorphic in
      let passed =
        S.map_term
          (S.environments_passed ~given:[ id.pid_str ]
             ~parameters:
               (List.map worker.callbacks ~f:(fun c ->
                    S.mk_id ~loc:at (Ident.name c.callback_parameter))))
          t
      in
      formula env passed
  | Tvar q, _
    when List.Assoc.mem env.ctx.given.preds (logical_key env q) ~equal:String.equal ->
      let key = logical_key env q in
      let raven, types =
        List.Assoc.find_exn env.ctx.given.preds key ~equal:String.equal
      in
      let* raven = predicate_target env ~at ~key ~target:raven args in
      let+ args = predicate_arguments env ~at ~display:(qualid_key q) key types args in
      R.Expr.call ~loc:l (qualified_name ~loc:l raven) args
  | Tvar q, args when Option.is_some (logical_signature env q) ->
      logical_application ~term:t env ~at
        (Option.value_exn (logical_signature env q))
        args
  | Tvar q, args when mathematical_list_length env ~at q ->
      let+ args = State.all args ~f:(formula env) in
      R.Expr.call ~loc:l (R.Name.make ~loc:l ~path:[ "List" ] "len") args
  | Tvar q, args when Option.is_some (runtime_spec env q) ->
      let target = Qualified_name.to_string (Option.value_exn (runtime_spec env q)) in
      let* target =
        let registry = env.ctx.given.polymorphic_functions in
        match
          if List.is_empty registry.entries then None
          else Source.value_path env.ctx.given.env q
        with
        | Some path when Path_bindings.mem registry path ->
            let* expression =
              State.of_result
                (Source.infer_typed_logical_expression
                   ~type_variables:(source_type_variables env.ctx.given)
                   ~is_list:(is_list_term env) env.ctx.given.env
                   ~functions:(List.map env.funcs ~f:fst)
                   ~variables:(Logical_context.variables env)
                   t)
            in
            let rec callee (expression : Typedtree.expression) =
              match expression.exp_desc with
              | Texp_apply (function_, _) -> callee function_
              | Texp_ident (_, _, declaration) -> Some (declaration, expression.exp_type)
              | _ -> None
            in
            begin match callee expression with
            | Some (declaration, occurrence) ->
                State.polymorphic_call env.ctx ~at ~path ~declaration:declaration.val_type
                  ~occurrence ~target
            | None ->
                State.of_result (unsupported at "This polymorphic logical application")
            end
        | Some _ | None -> State.return target
      in
      let* () = State.note_call env.ctx.given target in
      let+ args = State.all args ~f:(formula env) in
      R.Expr.call ~loc:l (qualified_name ~loc:l target) args
  | Tvar (Qdot (parent, _) as q), _ when Option.is_some (resource_module env parent) ->
      State.of_result (error at ("Unknown proof module member " ^ qualid_key q))
  | Tvar q, args when Option.is_some (collection_builtin env q) ->
      collection_application env ~at (Option.value_exn (collection_builtin env q)) args
  | Tvar (Qid { pid_str = "not"; _ }), [ a ] ->
      let+ a = formula env a in
      R.Expr.not_ ~loc:l a
  | Tvar (Qid { pid_str = "waiting"; _ }), _ when Option.is_some (waiting_application t)
    ->
      (* Some call of the pending field, or of its copies, waits on the key. *)
      let s, field, key = Option.value_exn (waiting_application t) in
      let* pendings = State.of_result (pending_registrations env ~at s field) in
      let* key = formula env key in
      let hc = R.Expr.var ~loc:l (name ~loc:l "hc") in
      State.return
        (List.reduce_exn ~f:(R.Expr.binary ~loc:l Or)
           (List.map pendings ~f:(fun (registrations, on) ->
                R.Expr.exists ~loc:l
                  [ R.Var.make ~loc:l (ident ~loc:l "hc") (R.Type.ref ~loc:l) ]
                  (R.Expr.binary ~loc:l And
                     (R.Expr.binary ~loc:l In hc registrations)
                     (R.Expr.binary ~loc:l Eq (R.Expr.index ~loc:l on hc) key)))))
  | ( Tvar (Qid { pid_str = "own"; _ }),
      ( [ location; v ]
      | [ location; v; _ ]
      | [ location; v; _; _ ]
      | [ location; v; _; _; _ ] ) ) ->
      let* expected =
        match ghost_projection env location with
        | None -> State.return (location_type env location)
        | Some (field, owner) ->
            let+ _, field =
              State.of_result
                (specialize_ghost_field env ~at:location.term_loc
                   ?expected:(term_type env v) field owner)
            in
            Some field.Source.field_value
      in
      let* () =
        match (ghost_projection env location, expected) with
        | Some _, Some expected ->
            State.of_result
              (Source.check_logical_expression
                 ~type_variables:(source_type_variables env.ctx.given)
                 env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                 ~variables:(Logical_context.variables env)
                 ~expected v)
        | _ -> State.return ()
      in
      let* frozen =
        match (ghost_projection env location, location.term_desc) with
        | None, Tfield (owner, Qid label) ->
            begin match term_type env owner with
            | Some typ -> State.frozen_field env.ctx.given ~at typ label.pid_str
            | None -> State.return None
            end
        | _ -> State.return None
      in
      let* writer =
        match args with
        | [ _; _; _; writer ] ->
            let* () =
              match frozen with
              | Some _ -> State.return ()
              | None ->
                  State.of_result
                    (error at "The writer argument is supported only for Frozen fields")
            in
            let* owner_type = State.of_result (Source.ghost_type env.ctx.given.env ~at) in
            let* () =
              State.of_result
                (Source.check_logical_expression
                   ~type_variables:(source_type_variables env.ctx.given)
                   env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                   ~variables:(Logical_context.variables env)
                   ~expected:owner_type writer)
            in
            State.map (formula env writer) ~f:Option.some
        | _ -> State.return None
      in
      let* receiver =
        match (frozen, location.term_desc) with
        | Some _, Tfield (owner, _) -> State.map (formula env owner) ~f:Option.some
        | _ -> State.return None
      in
      let* cell_entry =
        match array_cell location with
        | None -> State.return None
        | Some (array, index) ->
            let* element =
              State.of_result
                (Report.expect ~at "The array whose cell this is"
                   (Option.bind (term_type env array) ~f:(array_element env)))
            in
            let* entry = State.cell_field env.ctx.given ~at element Prelude.array_entry in
            let+ index = formula env index in
            Some (entry, index)
      in
      let* location, release_location = location_with_release ?expected env location in
      let* v = expected_formula env expected v in
      let* lower =
        match args with
        | [ _; _; _; _; lower ] ->
            let* () =
              if Option.is_some release_location then State.return ()
              else
                State.of_result
                  (error at "A release bound requires visibility-aware atomic ownership")
            in
            let* expected = State.of_result (visibility_view_type env.ctx.given ~at) in
            let* () =
              State.of_result
                (Source.check_logical_expression
                   ~type_variables:(source_type_variables env.ctx.given)
                   env.ctx.given.env
                   ~variables:(Logical_context.variables env)
                   ~functions:(List.map env.funcs ~f:fst) ~expected lower)
            in
            State.map (formula env lower) ~f:Option.some
        | _ -> State.return None
      in
      let+ fraction =
        match args with
        | [ _; _; fraction ] | [ _; _; fraction; _ ] | [ _; _; fraction; _; _ ] ->
            let* () =
              match ghost_projection env (List.hd_exn args) with
              | Some (field, _) when resource_field env field ->
                  State.of_result
                    (error at "Resource fields do not take a fractional permission")
              | _ -> State.return ()
            in
            let* permission_type =
              State.of_result
                (source_type env.ctx.given ~at
                   (S.PTtyapp
                      (Qdot (Qid (S.mk_id ~loc:at "Permission"), S.mk_id ~loc:at "t"), [])))
            in
            let* () =
              State.of_result
                (Source.check_logical_expression
                   ~type_variables:(source_type_variables env.ctx.given)
                   env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                   ~variables:(Logical_context.variables env)
                   ~expected:permission_type fraction)
            in
            let+ fraction = formula env fraction in
            [ fraction ]
        | _ -> State.return []
      in
      let value_ownership =
        match cell_entry with
        | None -> R.Expr.own ~loc:l ([ location; v ] @ fraction)
        | Some (entry, index) ->
            (* The entry at the index of the array's map of entries. *)
            let fraction =
              match fraction with [ q ] -> q | _ -> R.Expr.real ~loc:l 1.0
            in
            R.Expr.own ~loc:l
              [
                location;
                R.Expr.call ~loc:l (qualified_name ~loc:l entry) [ index; v; fraction ];
              ]
      in
      begin match (frozen, receiver) with
      | Some family, Some receiver ->
          let permission =
            match fraction with [ fraction ] -> fraction | _ -> R.Expr.real ~loc:l 1.0
          in
          let ownership writer =
            R.Expr.call ~loc:l
              (qualified_name ~loc:l (family ^ ".ownership"))
              [ receiver; v; permission; writer ]
          in
          begin match writer with
          | Some writer -> ownership writer
          | None ->
              let writer_name = "caravan$frozen_writer" in
              let writer = R.Expr.var ~loc:l (name ~loc:l writer_name) in
              R.Expr.exists ~loc:l
                [ R.Var.make ~loc:l (ident ~loc:l writer_name) (R.Type.ref ~loc:l) ]
                (ownership writer)
          end
      | _ ->
          begin match release_location with
          | None -> value_ownership
          | Some release_location ->
              let release_name = "caravan$atomic_release" in
              let release = R.Expr.var ~loc:l (name ~loc:l release_name) in
              R.Expr.exists ~loc:l
                [
                  R.Var.make ~loc:l (ident ~loc:l release_name)
                    (Visibility_contract.view_type ~loc:l);
                ]
                (R.Expr.binary ~loc:l And value_ownership
                   (let ownership =
                      R.Expr.own ~loc:l ([ release_location; release ] @ fraction)
                    in
                    match lower with
                    | None -> ownership
                    | Some lower ->
                        R.Expr.binary ~loc:l And ownership
                          (R.Expr.binary ~loc:l Subseteq lower release)))
          end
      end
  | Tvar (Qdot (Qid { pid_str = "Array"; _ }, { pid_str = "length"; _ })), [ array ]
    when Option.is_some (Option.bind (term_type env array) ~f:(array_element env)) ->
      let element =
        Option.value_exn (Option.bind (term_type env array) ~f:(array_element env))
      in
      let* length = State.cell_field env.ctx.given ~at element Prelude.array_length in
      let+ array = formula env array in
      R.Expr.call ~loc:l (qualified_name ~loc:l length) [ array ]
  | Tvar (Qid { pid_str = "([])"; _ }), [ s; i ] ->
      let* s = formula env s in
      let+ i = formula env i in
      R.Expr.index ~loc:l s i
  | Tvar (Qid { pid_str = "++"; pid_fixity = Infix; _ }), [ a; b ] ->
      (* Concatenating sequences, as list literals are here. *)
      let operand (t : S.term) =
        match list_literal t with
        | Some elements ->
            let+ elements = State.all elements ~f:(formula env) in
            R.Expr.seq ~loc:(loc t.term_loc) elements
        | None -> formula env t
      in
      let* a = operand a in
      let+ b = operand b in
      R.Expr.call ~loc:l (R.Name.make ~loc:l "++") [ a; b ]
  | Tvar (Qid { pid_str = "-"; pid_fixity = Prefix; _ }), [ a ] ->
      let* () = State.of_result (numeric_check env ~at [ a ]) in
      let+ a = formula env a in
      R.Expr.neg ~loc:l a
  | Tvar (Qid { pid_str = "@"; pid_fixity = Infix; _ }), [ a; b ] ->
      let* a = formula env a in
      let+ b = formula env b in
      R.Expr.call ~loc:l (R.Name.make ~loc:l ~path:[ "List" ] "++") [ a; b ]
  | Tvar (Qid ({ pid_str = operator; pid_fixity = Infix; _ } as id)), [ a; b ] ->
      begin match spec_binop operator with
      | None ->
          State.of_result (unsupported at (Printf.sprintf "The operator %s" operator))
      | Some op -> (
          let* () =
            State.of_result
              (match operator with
              | "+" | "-" | "*" | "/" | "mod" | "<" | ">" | "<=" | ">=" ->
                  numeric_check env ~at [ a; b ]
              | _ -> Ok ())
          in
          let* () =
            State.of_result
              (match operator with
              | "=" | "<>" | "==" | "!=" | "===" | "=/=" | "&&" | "||" | "/\\" | "\\/"
              | "->" | "<->"
                when generic_operands env [ a; b ] ->
                  Source.check_logical_expression
                    ~type_variables:(source_type_variables env.ctx.given)
                    ~is_list:(is_list_term env) env.ctx.given.env
                    ~functions:(List.map env.funcs ~f:fst)
                    ~variables:(Logical_context.variables env)
                    ~expected:Predef.type_bool t
              | _ -> Ok ())
          in
          let* () = State.of_result (equality_check env id operator a b) in
          (* A literal compared with a sequence is one. *)
          let a_type = term_type env a and b_type = term_type env b in
          let* a = expected_formula env b_type a in
          let+ b = expected_formula env a_type b in
          match op with
          | Div -> prelude_call ~loc:l Prelude.div [ a; b ]
          | Mod -> prelude_call ~loc:l Prelude.mod_ [ a; b ]
          | _ -> R.Expr.binary ~loc:l op a b)
      end
  | Tvar (Qid { pid_str = c; _ }), _ when is_constructor c -> constructor env t args
  | Tvar (Qdot (_, id)), _ when is_constructor id.pid_str -> constructor env t args
  | Tvar q, _ :: _
    when List.Assoc.mem env.funcs (logical_key env q) ~equal:String.equal
         && not
              (List.exists env.ctx.given.proof_support.runtime_functions.entries
                 ~f:(fun (_, target) ->
                   String.equal
                     (Qualified_name.to_string target)
                     (List.Assoc.find_exn env.funcs (logical_key env q)
                        ~equal:String.equal))) ->
      let f = logical_key env q in
      (* A predicate's arguments have its parameters' types. *)
      let expected =
        match List.Assoc.find env.ctx.given.preds f ~equal:String.equal with
        | Some (_, types) when List.length types = List.length args ->
            List.map types ~f:Option.some
        | _ -> List.map args ~f:(fun _ -> None)
      in
      let+ args =
        State.all (List.zip_exn expected args) ~f:(fun (expected, a) ->
            expected_formula env expected a)
      in
      let func = List.Assoc.find_exn env.funcs f ~equal:String.equal in
      R.Expr.call ~loc:l (qualified_name ~loc:l func) args
  | Tvar (Qid { pid_str = "to_sequence"; _ }), args ->
      if List.length args <> 1 then
        State.of_result (error at "to_sequence expects a list")
      else
        let* _ =
          State.of_result
            (Source.infer_logical_expression
               ~type_variables:(source_type_variables env.ctx.given)
               ~is_list:(is_list_term env) env.ctx.given.env
               ~functions:(List.map env.funcs ~f:fst)
               ~variables:(Logical_context.variables env)
               t)
        in
        let+ args = State.all args ~f:(formula env) in
        R.Expr.call ~loc:l (R.Name.make ~loc:l ~path:[ "Seq" ] "of_list") args
  | Tvar (Qid { pid_str = ("length" | "last" | "drop" | "take") as f; _ }), args -> begin
      (* The builtins apply to sequences; a list would reach Raven ill-typed. *)
      let* () =
        match List.last args with
        | Some sequence when is_list_term env sequence ->
            State.of_result
              (error sequence.term_loc
                 (if String.equal f "length" then
                    "length applies to sequences; use List.length for lists"
                  else
                    Printf.sprintf
                      "%s applies to sequences; convert a list with to_sequence" f))
        | _ -> State.return ()
      in
      let* args = State.all args ~f:(formula env) in
      let length s =
        R.Expr.call ~loc:l (R.Name.make ~loc:l ~path:[ "Seq" ] "length") [ s ]
      in
      match (f, args) with
      | "length", [ s ] -> State.return (length s)
      | "last", [ s ] ->
          State.return
            (R.Expr.index ~loc:l s
               (R.Expr.binary ~loc:l Minus (length s) (R.Expr.int ~loc:l 1)))
      | "drop", [ n; s ] -> State.return (R.Expr.slice_from ~loc:l s n)
      | "take", [ n; s ] -> State.return (R.Expr.slice_to ~loc:l s n)
      | _ ->
          State.of_result
            (error at
               (Printf.sprintf "%s expects %s" f
                  (if String.equal f "drop" || String.equal f "take" then
                     "a length and a sequence"
                   else "a sequence")))
    end
  | Tvar q, args when Option.is_some (list_function q) ->
      let+ args = State.all args ~f:(formula env) in
      let f = Option.value_exn (list_function q) in
      R.Expr.call ~loc:l (R.Name.make ~loc:l ~path:[ "List" ] f) args
  | _ -> State.of_result (unsupported at "A call of a function in a contract")

and field_selection ?(expected = Predef.type_bool) env (field : Access_fields.t)
    (application : S.term) owner =
  let at = application.term_loc in
  let l = loc at in
  let* () =
    State.of_result
      (Source.check_logical_expression
         ~type_variables:(source_type_variables env.ctx.given)
         env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
         ~variables:(Logical_context.variables env)
         ~expected application)
  in
  let* owner_type =
    State.of_result
      (Source.infer_logical_expression
         ~type_variables:(source_type_variables env.ctx.given)
         env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
         ~variables:(Logical_context.variables env)
         owner)
  in
  let* receiver = formula env owner in
  let rec project (pattern : Typedtree.pattern) typ receiver =
    match pattern.pat_desc with
    | Tpat_var _ -> State.return (typ, receiver, R.Expr.bool ~loc:l true)
    | Tpat_construct (_, constructor, [ inner ], _) ->
        begin match
          occurrence_constructor ~environment:pattern.pat_env env.data typ constructor
        with
        | Some (_, constructor) ->
            begin match (constructor.args, constructor.fields) with
            | [ inner_type ], [ slot ] ->
                let condition =
                  R.Expr.is_ ~loc:l receiver (ident ~loc:l constructor.raven)
                in
                let+ typ, receiver, selected =
                  project inner inner_type
                    (R.Expr.field ~loc:l receiver (qualified_name ~loc:l slot))
                in
                (typ, receiver, R.Expr.binary ~loc:l And condition selected)
            | _ ->
                State.of_result (unsupported at "This shared-field receiver projection")
            end
        | None ->
            State.of_result (unsupported at "This shared-field receiver constructor")
        end
    | _ -> State.of_result (unsupported at "This shared-field receiver pattern")
  in
  let* receiver_type, receiver, selected =
    project field.receiver_pattern owner_type receiver
  in
  let* family =
    match field.kind with
    | S.Frozen -> State.frozen_field env.ctx.given ~at receiver_type field.label.lbl_name
    | S.Relaxed ->
        State.relaxed_field env.ctx.given ~at receiver_type field.label.lbl_name
  in
  let+ family = State.of_result (Report.expect ~at "The shared field family" family) in
  (family, receiver, selected)

and frozen_selection ?(expected = Predef.type_bool) env field application owner =
  field_selection ~expected env field application owner

and typed_arguments env ~at inputs args =
  let is_list = is_list_term env in
  if List.length args <> List.length inputs then
    State.of_result
      (error at (Printf.sprintf "Expected %d arguments" (List.length inputs)))
  else
    State.all (List.zip_exn inputs args) ~f:(fun (ty, value) ->
        let sequence =
          match Datatypes.desc env.data ty with
          | Tconstr (path, [ _ ], _) ->
              Option.exists (Datatypes.find env.data path) ~f:Datatypes.is_sequence
          | _ -> false
        in
        let* () =
          State.of_result
            (if sequence then
               Signature_contract.terms ~expected:ty ~logical_types:env.data
                 ~predicates:(fun q ->
                   Option.map
                     (List.Assoc.find env.ctx.given.preds (logical_key env q)
                        ~equal:String.equal)
                     ~f:snd)
                 ~environment:env.ctx.given.env
                 ~variables:(Logical_context.variables env)
                 [ value ]
             else
               Source.check_logical_expression
                 ~type_variables:(source_type_variables env.ctx.given)
                 ~is_list env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                 ~variables:(Logical_context.variables env)
                 ~expected:ty value)
        in
        let* value = expected_formula env (Some ty) value in
        let+ raven_type = State.typ env.ctx ~at ty in
        R.Expr.annotated value raven_type)

and predicate_arguments env ~at ?display key types args =
  let target =
    Option.value_map
      (List.Assoc.find env.ctx.given.preds key ~equal:String.equal)
      ~default:key ~f:fst
  in
  let* instance = State.of_result (predicate_instance env ~at ~key ~target args) in
  let types =
    Option.value_map instance ~default:types ~f:(fun (worker, arguments) ->
        Generic_predicates.parameter_types worker arguments)
  in
  match
    List.Assoc.find env.ctx.given.proof_support.predicate_inputs key ~equal:String.equal
  with
  | None ->
      if List.length types = List.length args then
        State.all (List.zip_exn types args) ~f:(fun (ty, value) ->
            expected_formula env (Some ty) value)
      else State.all args ~f:(formula env)
  | Some minimum ->
      let maximum = List.length types and arity = List.length args in
      if arity < minimum || arity > maximum then
        State.of_result
          (error at
             (Printf.sprintf "Predicate %s expects between %d and %d arguments"
                (Option.value display ~default:key)
                minimum maximum))
      else typed_arguments env ~at (List.take types arity) args

and logical_application ?expected ?term env ~at signature args =
  let l = loc at in
  let* () =
    if List.length args = List.length signature.lemma_inputs then State.return ()
    else
      State.of_result
        (error at
           (Printf.sprintf "%s expects %d arguments" signature.lemma_raven
              (List.length signature.lemma_inputs)))
  in
  let* signature = instantiate_proof_signature env ~at ?expected ?term signature args in
  let+ args = typed_arguments env ~at signature.lemma_inputs args in
  let n = qualified_name ~loc:l signature.lemma_raven in
  if signature.lemma_constant then R.Expr.var ~loc:l n else R.Expr.call ~loc:l n args

(** The formula [t], with the names free in it that can be typed existentially quantified,
    as [n] in [own x.next n && lseg n t]. *)
and quantified env (t : S.term) =
  let l = loc t.term_loc in
  let* free = free_typed ~lenient:true env [ t ] ~at:t.term_loc in
  let env =
    List.fold free ~init:env ~f:(fun env (x, raven, ty, _, _) ->
        { (bind env x (Raven raven)) with var_types = (x, ty) :: env.var_types })
  in
  let+ body = formula env t in
  match free with
  | [] -> body
  | _ ->
      let vars =
        List.map free ~f:(fun (_, raven, _, typ, l) ->
            R.Var.make ~loc:l (ident ~loc:l raven) typ)
      in
      R.Expr.exists ~loc:l vars body

(** The location [t], as in [own r.count n]: a field of a variable of known type. *)
and location_of ?expected env (t : S.term) =
  let+ location, _ = location_with_release ?expected env t in
  location

and location_with_release ?expected env (t : S.term) =
  let at = t.term_loc in
  let l = loc at in
  let located ?(atomic = false) receiver field =
    let location = R.Expr.field ~loc:l receiver (qualified_name ~loc:l field) in
    let release =
      if atomic && visibility_encoding env.ctx.given then
        let contents = Qualified_name.of_string field in
        Some
          (R.Expr.field ~loc:l receiver
             (R.Name.make ~loc:l ~path:contents.path "release"))
      else None
    in
    (location, release)
  in
  let* () =
    let owner = match t.term_desc with Tfield (owner, _) -> owner | _ -> t in
    match term_type env owner with
    | Some typ -> (
        match Types.get_desc (Ctype.expand_head env.ctx.given.env typ) with
        | Tconstr (path, _, _) when opaque_module_path env path ->
            State.of_result
              (error at
                 "Ownership of an abstract module type must be exposed through a \
                  predicate")
        | _ -> State.return ())
    | None -> State.return ()
  in
  match (array_cell t, ghost_projection env t) with
  | Some (array, index), _ ->
      let* element =
        State.of_result
          (Report.expect ~at "The array whose cell this is"
             (Option.bind (term_type env array) ~f:(array_element env)))
      in
      let* field = State.cell_field env.ctx.given ~at element Prelude.array_entries in
      let+ array = formula env array in
      (R.Expr.field ~loc:l array (qualified_name ~loc:l field), None)
  | None, Some (field, owner) ->
      let* field = instantiate_ghost_field env ~at ?expected field owner in
      let* () =
        match term_type env owner with
        | None -> State.return ()
        | Some actual
          when Ctype.is_equal env.ctx.given.env false [ field.field_owner ] [ actual ] ->
            State.return ()
        | Some _ ->
            State.of_result
              (error owner.term_loc "This ghost field has a different owner type")
      in
      let* () =
        State.of_result
          (Source.check_logical_expression
             ~type_variables:(source_type_variables env.ctx.given)
             env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
             ~variables:(Logical_context.variables env)
             ~expected:field.field_owner owner)
      in
      let+ owner = formula env owner in
      (R.Expr.field ~loc:l owner (qualified_name ~loc:l (ghost_field_name field)), None)
  | None, None -> (
      let* () =
        match spine t [] with
        | ( { term_desc = Tvar (Qdot (Qid m, operation)); _ },
            [ { term_desc = Tvar field; _ }; _ ] )
          when String.equal m.pid_str "Ghost" && String.equal operation.pid_str "at" ->
            State.of_result
              (error (S.qualid_loc field) "Unknown or inaccessible ghost field")
        | _ -> State.return ()
      in
      (* A cast of a variable, as a callback clause's outer parameter becomes at a
         lambda, locates the variable's field. *)
      let t =
        match t.term_desc with
        | Tfield
            ({ term_desc = Tcast (({ term_desc = Tvar _; _ } as owner), _); _ }, label) ->
            { t with term_desc = Tfield (owner, label) }
        | _ -> t
      in
      match t.term_desc with
      | Tfield
          ({ term_desc = Tvar (Qid { pid_str = x; _ }); _ }, Qid { pid_str = label; _ })
        -> begin
          let* r = formula env { t with term_desc = Tvar (Qid (S.mk_id ~loc:at x)) } in
          match List.Assoc.find env.var_types x ~equal:String.equal with
          | None ->
              State.of_result
                (error at (Printf.sprintf "The type of %s is not known here" x))
          | Some typ -> begin
              let* field = State.field_of_type env.ctx.given ~at typ label in
              match (field, atomic_in_record env.ctx typ label) with
              | Some field, _ -> State.return (located r field)
              | None, Some atomic -> begin
                  (* An atomic that an immutable record holds. *)
                  let atomic_ref = R.Expr.field ~loc:l r (qualified_name ~loc:l label) in
                  let* field = State.field_of_type env.ctx.given ~at atomic "" in
                  match field with
                  | Some field -> State.return (located ~atomic:true atomic_ref field)
                  | None ->
                      State.of_result
                        (error at (Printf.sprintf "%s has no mutable field %s" x label))
                end
              | None, None ->
                  State.of_result
                    (error at (Printf.sprintf "%s has no mutable field %s" x label))
            end
        end
      | Tvar (Qid { pid_str = x; _ }) -> begin
          let* r = formula env t in
          let* field =
            match List.Assoc.find env.var_types x ~equal:String.equal with
            | None ->
                State.of_result
                  (error at (Printf.sprintf "The type of %s is not known here" x))
            | Some typ -> State.field_of_type env.ctx.given ~at typ ""
          in
          match field with
          | Some field -> State.return (located ~atomic:true r field)
          | None ->
              State.of_result
                (error at
                   (Printf.sprintf "%s is not an atomic, as owned without a field" x))
        end
      | _ -> begin
          (* An atomic given by an expression, as [last s.cells]. *)
          let* typ = State.of_result (equality_term_type env t) in
          let* field = State.field_of_type env.ctx.given ~at typ "" in
          match field with
          | Some field ->
              let+ r = formula env t in
              located ~atomic:true r field
          | None ->
              State.of_result
                (unsupported at
                   "This location, other than a field of a variable or an atomic,")
        end)

(** The constructor [t], or the application [t] of a constructor to [args]. *)
and constructor ?expected env (t : S.term) args =
  let at = t.term_loc in
  let l = loc at in
  let head, _ = spine t [] in
  let q = match head.term_desc with Tvar q -> q | _ -> Qid (S.mk_id ~loc:at "") in
  let c_name = qualid_key q in
  match find_constructor env q with
  | None ->
      State.of_result
        (error head.term_loc (Printf.sprintf "Unbound constructor %s" c_name))
  | Some (d, c) ->
      let tuple (a : S.term) =
        match a.term_desc with Ttuple ts -> Some ts | _ -> None
      in
      let* args = State.of_result (ctor_args ~at (List.length c.fields) args ~tuple) in
      let* occurrence =
        match expected with
        | Some _ -> State.return expected
        | None when List.is_empty d.parameters || List.is_empty args -> State.return None
        | None ->
            State.map ~f:Option.some
              (State.of_result
                 (Source.infer_logical_expression
                    ~type_variables:(source_type_variables env.ctx.given)
                    env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                    ~variables:(Logical_context.variables env)
                    t))
      in
      let data, ctor =
        Option.value
          (Option.bind occurrence ~f:(fun occurrence ->
               find_constructor ~occurrence env q))
          ~default:(d, c)
      in
      let* args =
        if Option.is_some occurrence && List.length ctor.args = List.length args then
          State.all (List.zip_exn ctor.args args) ~f:(fun (typ, argument) ->
              expected_formula env (Some typ) argument)
        else State.all args ~f:(formula env)
      in
      let value =
        match shared_exception env.ctx ctor with
        | Some app -> shared_exception_call ~loc:l app "make" ctor args
        | None -> R.Expr.call ~loc:l (Datatypes.ctor_name ~loc:l data ctor) args
      in
      begin match expected with
      | Some expected when not (List.is_empty data.parameters) ->
          let+ typ = State.typ env.ctx ~at expected in
          R.Expr.annotated value typ
      | Some _ | None -> State.return value
      end

and record ?expected env (t : S.term) base updates =
  let at = t.term_loc in
  let l = loc at in
  let* record_type =
    match (expected, base) with
    | Some expected, _ -> State.return (Some expected)
    | None, Some base -> State.return (term_type env base)
    | None, None ->
        State.map ~f:Option.some
          (State.of_result
             (Source.infer_logical_expression
                ~type_variables:(source_type_variables env.ctx.given)
                env.ctx.given.env ~functions:(List.map env.funcs ~f:fst)
                ~variables:(Logical_context.variables env)
                t))
  in
  match Option.bind record_type ~f:(logical_record env) with
  | None -> State.of_result (error at "This record is not of a logical record type")
  | Some (data, constructor, fields) ->
      let* () =
        State.iter updates ~f:(fun ((field : S.id), _) ->
            if List.Assoc.mem fields field.pid_str ~equal:String.equal then
              State.return ()
            else
              State.of_result
                (error field.pid_loc
                   (Printf.sprintf "This record has no field %s" field.pid_str)))
      in
      let* arguments =
        State.all fields ~f:(fun (label, field_type) ->
            match
              ( List.find updates ~f:(fun ((field : S.id), _) ->
                    String.equal field.pid_str label),
                base )
            with
            | Some (_, value), _ -> expected_formula env (Some field_type) value
            | None, Some base ->
                formula env (S.mk_term (Tfield (base, Qid (S.mk_id ~loc:at label))) at)
            | None, None ->
                State.of_result
                  (error at (Printf.sprintf "This record has no field %s" label)))
      in
      let value =
        R.Expr.call ~loc:l (Datatypes.ctor_name ~loc:l data constructor) arguments
      in
      begin match expected with
      | Some expected when not (List.is_empty data.parameters) ->
          let+ typ = State.typ env.ctx ~at expected in
          R.Expr.annotated value typ
      | Some _ | None -> State.return value
      end

(** A match on the value [v] in a contract: a Raven match if the cases are flat, and
    otherwise conditional expressions, whose last case is not tested. *)
and spec_match env ~at ?scrutinee ?scrutinee_type v (cases : (S.pat * S.term) list) =
  let l = loc at in
  let flat_arg (p : S.pat) =
    match p.pat_desc with Pwild -> Some None | Pid id -> Some (Some id) | _ -> None
  in
  let rec flat seen = function
    | [] -> Some []
    | [ ((p : S.pat), body) ] when Option.is_some (flat_arg p) ->
        Some [ (`Any (Option.join (flat_arg p)), (p, body)) ]
    | ((p : S.pat), body) :: rest ->
        begin match p.pat_desc with
        | Pconstr (q, arg) -> begin
            let args =
              match arg with
              | None -> Some []
              | Some { pat_desc = Ptuple ps; _ } -> Option.all (List.map ps ~f:flat_arg)
              | Some p -> Option.map (flat_arg p) ~f:(fun a -> [ a ])
            in
            match (find_constructor env q, args) with
            | Some (_, c), Some args
              when List.length args = List.length c.fields
                   && not (List.mem seen c.raven ~equal:String.equal) ->
                Option.map
                  (flat (c.raven :: seen) rest)
                  ~f:(fun rest -> (`Ctor (c, args), (p, body)) :: rest)
            | _ -> None
          end
        | _ -> None
        end
  in
  let indexed =
    Option.exists scrutinee_type ~f:(fun typ ->
        Option.is_some
          (Datatypes.indexed_instance env.data (Datatypes.expand env.data typ)))
  in
  match if indexed then None else flat [] cases with
  | Some flat ->
      let case = function
        | `Any id, (p, body) ->
            let env =
              Option.value_map id ~default:env ~f:(fun id ->
                  bind env id.S.pid_str (Value v))
            in
            let+ body =
              quantified (spec_case_env env ?scrutinee ?scrutinee_type p) body
            in
            (R.Expr.Default, body)
        | `Ctor ((c : Datatypes.ctor), args), (p, body) ->
            if env.logical_definition then begin
              let* _, bindings = State.of_result (spec_pattern env p v) in
              let env =
                List.fold bindings ~init:env ~f:(fun env (x, value) ->
                    bind env x (Value value))
              in
              let+ body =
                quantified (spec_case_env env ?scrutinee ?scrutinee_type p) body
              in
              ( R.Expr.Case
                  (ident ~loc:l c.raven, List.map args ~f:(fun _ -> ident ~loc:l "_")),
                body )
            end
            else begin
              (* A pattern variable keeps its name unless that would capture another
                 binding's, such as a lambda parameter's that the clause names. *)
              let taken x =
                List.exists env.vars ~f:(fun (source, bound) ->
                    match bound with
                    | Raven raven -> String.equal raven x && not (String.equal source x)
                    | Value _ | State _ -> false)
              in
              let* names =
                State.all args ~f:(function
                  | None -> State.return None
                  | Some (id : S.id) ->
                      let+ raven =
                        if taken id.pid_str then State.fresh id.pid_str
                        else State.return id.pid_str
                      in
                      Some (id, raven))
              in
              let var = function
                | None -> ident ~loc:l "_"
                | Some ((id : S.id), raven) -> ident ~loc:(loc id.pid_loc) raven
              in
              let env =
                List.fold names ~init:env ~f:(fun env -> function
                  | None -> env
                  | Some ((id : S.id), raven) -> bind env id.pid_str (Raven raven))
              in
              let+ body =
                quantified (spec_case_env env ?scrutinee ?scrutinee_type p) body
              in
              (R.Expr.Case (ident ~loc:l c.raven, List.map names ~f:var), body)
            end
      in
      let+ cases = State.all flat ~f:case in
      R.Expr.match_ ~loc:l v cases
  | None ->
      let case_body p binds body =
        quantified
          (List.fold binds ~init:(spec_case_env env ?scrutinee ?scrutinee_type p)
             ~f:(fun env (x, value) -> bind env x (Value value)))
          body
      in
      let rec chain = function
        | [] -> State.of_result (error at "A match needs at least one case")
        | [ (p, body) ] ->
            let* _, binds = State.of_result (spec_pattern env p v) in
            case_body p binds body
        | (p, body) :: rest -> begin
            let* cond, binds = State.of_result (spec_pattern env p v) in
            let* body = case_body p binds body in
            match cond with
            | None -> State.return body
            | Some cond ->
                let+ rest = chain rest in
                R.Expr.ite ~loc:l cond body rest
          end
      in
      chain cases
