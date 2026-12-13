(** Spec functors: functors of a [.mlp] without a source counterpart, whose outlines prove
    functions of the enclosing source. They and the [.mlp]'s module types become OCaml
    items of the source, which type and translate as its own functors: each function they
    prove is copied into them, its type constrained by the types its proof header gives.
*)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )
let error loc message = Error (Report.error Type loc message)
let name (id : S.id) : string Location.loc = { txt = id.pid_str; loc = id.pid_loc }

let qualid_name q : Longident.t Location.loc =
  { txt = Source_core.longident q; loc = S.qualid_loc q }

(** The OCaml declaration of a [.mlp] module type: its types. Its predicates are
    annotations, {!signature_annotations}. *)
let module_type ~(module_type_name : S.id) ~items ~(loc : Location.t) =
  let open Ast_helper in
  let types =
    List.filter_map items ~f:(function
      | S.Signature_type { signature_type_name; signature_type_params } ->
          let params =
            List.map signature_type_params ~f:(fun (p : S.id) ->
                ( Typ.var ~loc:p.pid_loc p.pid_str,
                  (Asttypes.NoVariance, Asttypes.NoInjectivity) ))
          in
          Some
            (Sig.type_ ~loc:signature_type_name.pid_loc Recursive
               [
                 Type.mk ~loc:signature_type_name.pid_loc ~params
                   (name signature_type_name);
               ])
      | Signature_predicate _ -> None)
  in
  Str.modtype ~loc (Mtd.mk ~loc ~typ:(Mty.signature ~loc types) (name module_type_name))

(** The predicates of the [.mlp]'s module types, as the annotations that declare them in a
    source signature, at their place in the [.mlp]. *)
let signature_annotations ~proof_text (declarations : S.proof_decl list) =
  List.concat_map declarations ~f:(function
    | S.Proof_module_type { module_type_items; _ } ->
        List.filter_map module_type_items ~f:(function
          | S.Signature_predicate { signature_predicate_loc = loc; _ } ->
              let text =
                String.sub proof_text ~pos:loc.loc_start.pos_cnum
                  ~len:(loc.loc_end.pos_cnum - loc.loc_start.pos_cnum)
              in
              Some
                {
                  Annotation.text;
                  loc;
                  origin = Some { position = loc.loc_start; loc };
                  outline = None;
                  parsed = None;
                }
          | Signature_type _ -> None)
    | _ -> [])

(** The labels of the parameters of the function [e], in order. *)
let rec parameter_labels (e : Parsetree.expression) =
  match e.pexp_desc with
  | Pexp_function (params, _, body) ->
      let labels =
        List.filter_map params ~f:(fun param ->
            match param.pparam_desc with
            | Pparam_val (label, _, _) -> Some label
            | Pparam_newtype _ -> None)
      in
      begin match body with
      | Pfunction_body body -> labels @ parameter_labels body
      | Pfunction_cases _ -> labels @ [ Asttypes.Nolabel ]
      end
  | Pexp_newtype (_, e) | Pexp_constraint (e, _) -> parameter_labels e
  | _ -> []

(** The header of the contract that [outline] gives, if any. *)
let outline_header ~proof_text (outline : S.outline) =
  match outline.outline_contract with
  | None -> Ok None
  | Some loc ->
      let text =
        String.sub proof_text ~pos:loc.loc_start.pos_cnum
          ~len:(loc.loc_end.pos_cnum - loc.loc_start.pos_cnum)
      in
      let annotation =
        {
          Annotation.text;
          loc;
          origin = Some { position = loc.loc_start; loc };
          outline = None;
          parsed = None;
        }
      in
      Result.map (Annotation.contract annotation) ~f:(fun contract -> contract.header)

(** [expression] constrained to the parameter and result types that [header] declares:
    [(l : t)], [(r : t) = f ...]. *)
let constrained (header : S.header option) (expression : Parsetree.expression) =
  let declared =
    Option.value_map header ~default:[] ~f:(fun header ->
        List.map header.hd_args ~f:(function
          | S.Lvar id ->
              List.Assoc.find header.hd_arg_types id.pid_str ~equal:String.equal
          | Lwild | Lunit _ | Lghost _ -> None))
  in
  let result = Option.bind header ~f:(fun header -> header.hd_ret_type) in
  let typed_until =
    match List.findi (List.rev declared) ~f:(fun _ t -> Option.is_some t) with
    | Some (from_end, _) -> Some (List.length declared - from_end)
    | None -> Option.map result ~f:(fun _ -> List.length declared)
  in
  match typed_until with
  | None -> Ok expression
  | Some count ->
      let loc = expression.pexp_loc in
      let declared = List.take declared count in
      let labels = parameter_labels expression in
      if List.length labels < List.length declared then
        error loc "The proof header names more parameters than the function has"
      else
        let result =
          Option.value_map result ~default:(Ast_helper.Typ.any ~loc ())
            ~f:(Source_core.core_type ~at:loc)
        in
        let typ =
          List.fold_right
            (List.zip_exn (List.take labels (List.length declared)) declared)
            ~init:result
            ~f:(fun (label, declared) result ->
              let parameter =
                Option.value_map declared ~default:(Ast_helper.Typ.any ~loc ())
                  ~f:(Source_core.core_type ~at:loc)
              in
              Ast_helper.Typ.arrow ~loc label parameter result)
        in
        Ok (Ast_helper.Exp.constraint_ ~loc expression typ)

(** The top-level item binding the function [function_name] in [structure], with the
    binding. *)
let top_level_binding (structure : Parsetree.structure) function_name =
  List.find_map (List.rev structure) ~f:(fun item ->
      match item.pstr_desc with
      | Pstr_value (_, bindings) ->
          List.find_map bindings ~f:(fun binding ->
              match Outline.pattern_name binding.pvb_pat with
              | Some bound when String.equal bound function_name -> Some (item, binding)
              | Some _ | None -> None)
      | _ -> None)

let has_module (structure : Parsetree.structure) module_name =
  List.exists structure ~f:(fun item ->
      match item.pstr_desc with
      | Pstr_module { pmb_name = { txt = Some bound; _ }; _ } ->
          String.equal bound module_name
      | _ -> false)

(** The copy of the function that [outline] proves, at the original's place: its
    annotations and the outline's steps apply to the copy. *)
let copy ~proof_text structure (outline : S.outline) =
  let function_name = outline.outline_name.pid_str in
  match top_level_binding structure function_name with
  | None ->
      error outline.outline_name.pid_loc
        ("The program defines no function " ^ function_name)
  | Some (item, binding) ->
      let* header = outline_header ~proof_text outline in
      let* expression = constrained header binding.pvb_expr in
      let recursive =
        match item.pstr_desc with
        | Pstr_value (recursive, _) -> recursive
        | _ -> Nonrecursive
      in
      Ok
        ( item.pstr_loc,
          Ast_helper.Str.value ~loc:item.pstr_loc recursive
            [ { binding with pvb_expr = expression } ] )

(** The OCaml functor that a spec functor of the [.mlp] stands for, spanning the functions
    it proves in the source. *)
let spec_functor ~proof_text structure ~(module_name : S.id) ~parameters ~outlines =
  let open Ast_helper in
  let* copies = Result.all (List.map outlines ~f:(copy ~proof_text structure)) in
  let copies =
    List.sort copies ~compare:(fun ((left : Location.t), _) ((right : Location.t), _) ->
        Int.compare left.loc_start.pos_cnum right.loc_start.pos_cnum)
  in
  let* loc =
    match (List.hd copies, List.last copies) with
    | Some (first, _), Some (last, _) -> Ok { first with loc_end = last.loc_end }
    | _ -> error module_name.pid_loc "A spec functor proves at least one function"
  in
  let items = List.map copies ~f:snd in
  let body =
    List.fold_right parameters ~init:(Mod.structure ~loc items) ~f:(fun parameter body ->
        let parameter =
          match parameter with
          | S.Proof_named_parameter (parameter, module_type) ->
              Parsetree.Named
                ( { txt = Some parameter.pid_str; loc = parameter.pid_loc },
                  Mty.ident ~loc:(S.qualid_loc module_type) (qualid_name module_type) )
          | Proof_unit_parameter _ -> Unit
        in
        Mod.functor_ ~loc parameter body)
  in
  Ok
    (Str.module_ ~loc
       (Mb.mk ~loc { txt = Some module_name.pid_str; loc = module_name.pid_loc } body))

(** The spec functors among [declarations]: proof modules with parameters and no source
    module of their name in [structure], with the outlines of the functions they prove. *)
let spec_functors structure (declarations : S.proof_decl list) =
  List.filter_map declarations ~f:(function
    | S.Proof_module
        { module_name; module_parameters = _ :: _ as parameters; module_outlines; _ }
      when not (has_module structure module_name.pid_str) ->
        Some (module_name, parameters, module_outlines)
    | _ -> None)

let proved_names outlines =
  List.map outlines ~f:(fun (o : S.outline) -> o.outline_name.pid_str)

let all_proved functors =
  List.concat_map functors ~f:(fun (_, _, outlines) -> proved_names outlines)

(** [structure] without the functions that [functors] prove: calls of them go through an
    instance of a functor. *)
let without_originals (structure : Parsetree.structure) functors =
  let proved = all_proved functors in
  let is_proved (binding : Parsetree.value_binding) =
    Option.exists
      (Outline.pattern_name binding.pvb_pat)
      ~f:(List.mem proved ~equal:String.equal)
  in
  Result.map
    (Result.all
       (List.map structure ~f:(fun (item : Parsetree.structure_item) ->
            match item.pstr_desc with
            | Pstr_value (_, bindings) when List.for_all bindings ~f:is_proved -> Ok None
            | Pstr_value (_, bindings) when List.exists bindings ~f:is_proved ->
                Report.unsupported item.pstr_loc
                  "A spec functor proving some functions of a let binding group"
            | _ -> Ok (Some item))))
    ~f:List.filter_opt

(** The OCaml module that a [.mlp] module without a source counterpart stands for: its
    type aliases, which the proof module no longer declares. *)
let mirror ~(module_name : S.id) ~declarations ~(loc : Location.t) =
  let open Ast_helper in
  let* types =
    Result.all
      (List.filter_map declarations ~f:(function
        | S.Proof_type { type_name; type_params; type_kind = Alias manifest; _ } ->
            let params =
              List.map type_params ~f:(fun (p : S.id) ->
                  ( Typ.var ~loc:p.pid_loc p.pid_str,
                    (Asttypes.NoVariance, Asttypes.NoInjectivity) ))
            in
            let manifest = Source_core.core_type ~at:type_name.pid_loc manifest in
            Some
              (Ok
                 (Str.type_ ~loc:type_name.pid_loc Recursive
                    [ Type.mk ~loc:type_name.pid_loc ~params ~manifest (name type_name) ]))
        | Proof_type { type_name; _ } ->
            Some
              (Report.unsupported type_name.pid_loc
                 "A data type in a proof module without a source module")
        | _ -> None))
  in
  let declarations =
    List.filter declarations ~f:(function S.Proof_type _ -> false | _ -> true)
  in
  Ok
    ( Str.module_ ~loc
        (Mb.mk ~loc
           { txt = Some module_name.pid_str; loc = module_name.pid_loc }
           (Mod.structure ~loc types)),
      declarations )

(** The OCaml application that [module N = F (A)] in the [.mlp] stands for, if [F] is one
    of [functors]. *)
let application functors (resource_name : S.id) (resource_functor : S.qualid) arguments =
  let open Ast_helper in
  let loc = resource_name.pid_loc in
  match resource_functor with
  | Qid functor_name
    when List.exists functors ~f:(fun ((spec : S.id), _, _) ->
             String.equal spec.pid_str functor_name.pid_str) ->
      let* arguments =
        Result.all
          (List.map arguments ~f:(function
            | S.Proof_module_argument argument ->
                Ok (Mod.ident ~loc:(S.qualid_loc argument) (qualid_name argument))
            | Proof_type_argument _ -> error loc "A spec functor's argument is a module"))
      in
      let applied =
        List.fold arguments
          ~init:
            (Mod.ident ~loc:functor_name.pid_loc
               { txt = Lident functor_name.pid_str; loc = functor_name.pid_loc })
          ~f:(fun applied argument -> Mod.apply ~loc applied argument)
      in
      Ok
        (Some
           (Str.module_ ~loc
              (Mb.mk ~loc { txt = Some resource_name.pid_str; loc } applied)))
  | Qid _ | Qdot _ -> Ok None

(** The places where [structure] refers to its top-level functions named [proved], by
    OCaml's scoping: [structure] as written, typed in [env]. *)
let references ~env (structure : Parsetree.structure) ~proved =
  let typed, _, _, _, _ = Typemod.type_structure env structure in
  let originals =
    List.concat_map typed.str_items ~f:(fun item ->
        match item.str_desc with
        | Tstr_value (_, bindings) ->
            List.filter_map bindings ~f:(fun binding ->
                match binding.vb_pat.pat_desc with
                | Tpat_var (id, _, _)
                  when List.mem proved (Ident.name id) ~equal:String.equal ->
                    Some id
                | _ -> None)
        | _ -> [])
  in
  let found = ref [] in
  let expr iterator (expression : Typedtree.expression) =
    begin match expression.exp_desc with
    | Texp_ident (Pident id, name, _) when List.mem originals id ~equal:Ident.same ->
        found := name.loc :: !found
    | _ -> ()
    end;
    Tast_iterator.default_iterator.expr iterator expression
  in
  let iterator = { Tast_iterator.default_iterator with expr } in
  iterator.structure iterator typed;
  !found

(** [items] with the references at [places] to a function that [instances] prove made
    through the one instance that proves it. *)
let retarget ~places ~instances (items : Parsetree.structure) =
  let target (loc : Location.t) function_name =
    match
      List.filter instances ~f:(fun (_, proved) ->
          List.mem proved function_name ~equal:String.equal)
    with
    | [ (instance, _) ] -> Ok instance
    | [] ->
        error loc
          (Printf.sprintf "No instance of a spec functor proving %s is in scope"
             function_name)
    | _ :: _ :: _ ->
        Report.unsupported loc
          (Printf.sprintf "A call of %s with several spec functor instances proving it"
             function_name)
  in
  let failures = ref [] in
  let expr mapper (expression : Parsetree.expression) =
    match expression.pexp_desc with
    | Pexp_ident { txt = Lident function_name; loc }
      when List.exists places ~f:(Declaration_scope.same_place loc) ->
        begin match target loc function_name with
        | Ok instance ->
            {
              expression with
              pexp_attributes =
                Ast_helper.Attr.mk ~loc
                  { txt = Outline.instance_attribute; loc }
                  (PStr [])
                :: expression.pexp_attributes;
              pexp_desc =
                Pexp_ident
                  {
                    txt =
                      Ldot ({ txt = Lident instance; loc }, { txt = function_name; loc });
                    loc;
                  };
            }
        | Error error ->
            failures := (loc, error) :: !failures;
            expression
        end
    | _ -> Ast_mapper.default_mapper.expr mapper expression
  in
  let mapper = { Ast_mapper.default_mapper with expr } in
  let items = List.map items ~f:(mapper.structure_item mapper) in
  match
    List.min_elt !failures
      ~compare:(fun ((left : Location.t), _) ((right : Location.t), _) ->
        Int.compare left.loc_start.pos_cnum right.loc_start.pos_cnum)
  with
  | Some (_, error) -> Error error
  | None -> Ok items

(** [structure] with the OCaml items that the module types, spec functors, modules without
    source counterparts and spec functor applications of [declarations] stand for, and the
    declarations without what those items now declare. The module types come first, each
    functor after the last function it proves, and the other modules after the last
    functor. *)
let synthesize ~env ~proof_text (structure : Parsetree.structure)
    (declarations : S.proof_decl list) =
  let module_types =
    List.filter_map declarations ~f:(function
      | S.Proof_module_type { module_type_name; module_type_items; module_type_loc } ->
          Some
            (module_type ~module_type_name ~items:module_type_items ~loc:module_type_loc)
      | _ -> None)
  in
  let spec = spec_functors structure declarations in
  let* functors =
    Result.all
      (List.map spec ~f:(fun (module_name, parameters, outlines) ->
           spec_functor ~proof_text structure ~module_name ~parameters ~outlines))
  in
  let* () =
    let spans =
      List.map functors ~f:(fun (item : Parsetree.structure_item) -> item.pstr_loc)
    in
    match
      List.find (List.cartesian_product spans spans) ~f:(fun ((a : Location.t), b) ->
          (not (phys_equal a b))
          && a.loc_start.pos_cnum < b.loc_end.pos_cnum
          && b.loc_start.pos_cnum < a.loc_end.pos_cnum)
    with
    | None -> Ok ()
    | Some (_, at) ->
        Report.unsupported at "Spec functors proving interleaved functions of the source"
  in
  let* modules, remaining =
    Result.map
      (Result.all
         (List.map declarations ~f:(fun declaration ->
              match declaration with
              | S.Proof_module ({ module_name; module_parameters = []; _ } as proof)
                when not (has_module structure module_name.pid_str) ->
                  let* item, module_declarations =
                    mirror ~module_name ~declarations:proof.module_declarations
                      ~loc:proof.module_loc
                  in
                  Ok (Some item, Some (S.Proof_module { proof with module_declarations }))
              | Proof_resource { resource_name; resource_functor; resource_arguments } ->
                  let* applied =
                    application spec resource_name resource_functor resource_arguments
                  in
                  Ok (applied, if Option.is_some applied then None else Some declaration)
              | _ -> Ok (None, Some declaration))))
      ~f:(fun results -> (List.filter_map results ~f:fst, List.filter_map results ~f:snd))
  in
  let instances =
    List.filter_map declarations ~f:(function
      | S.Proof_resource { resource_name; resource_functor = Qid functor_name; _ } ->
          List.find_map spec ~f:(fun ((spec_name : S.id), _, outlines) ->
              Option.some_if
                (String.equal spec_name.pid_str functor_name.pid_str)
                (resource_name.pid_str, proved_names outlines))
      | _ -> None)
  in
  let* structure =
    match spec with
    | [] -> Ok structure
    | _ :: _ ->
        let places = references ~env structure ~proved:(all_proved spec) in
        let* structure = without_originals structure spec in
        retarget ~places ~instances structure
  in
  let ends_before (at : Location.t) (item : Parsetree.structure_item) =
    item.pstr_loc.loc_end.pos_cnum <= at.loc_end.pos_cnum
  in
  let structure =
    List.fold functors ~init:structure ~f:(fun structure functor_item ->
        let before, after =
          List.split_while structure ~f:(ends_before functor_item.pstr_loc)
        in
        before @ (functor_item :: after))
  in
  let structure =
    let is_functor item = List.exists functors ~f:(phys_equal item) in
    let leading (item : Parsetree.structure_item) =
      match item.pstr_desc with Pstr_value _ | Pstr_eval _ -> false | _ -> true
    in
    let split =
      match List.findi (List.rev structure) ~f:(fun _ item -> is_functor item) with
      | Some (from_end, _) -> List.length structure - from_end
      | None -> List.length (List.take_while structure ~f:leading)
    in
    let before, after = List.split_n structure split in
    before @ modules @ after
  in
  Ok (module_types @ structure, remaining)

(** The contracts that the outlines of the spec functors of [declarations] give. *)
let spec_contracts structure declarations =
  List.concat_map (spec_functors structure declarations) ~f:(fun (_, _, outlines) ->
      List.filter_map outlines ~f:(fun (o : S.outline) -> o.outline_contract))

(** That only [contracts], of spec functors, give typed parameters [(x : t)] among the
    contracts of [annotations]: they instantiate the types of the functions copied. *)
let check_typed_parameters ~contracts (annotations : Annotation.t list) =
  let typed (header : S.header option) =
    Option.exists header ~f:(fun header ->
        (not (List.is_empty header.hd_arg_types)) || Option.is_some header.hd_ret_type)
  in
  Result.all_unit
    (List.map annotations ~f:(fun (annotation : Annotation.t) ->
         let at =
           Option.value_map annotation.origin ~default:annotation.loc ~f:(fun origin ->
               origin.loc)
         in
         let own = List.exists contracts ~f:(Declaration_scope.same_place at) in
         match Annotation.kind annotation with
         | Contract ->
             begin match Annotation.contract annotation with
             | Ok contract
               when (typed contract.header && not own)
                    || List.exists contract.callbacks ~f:(fun callback ->
                        typed callback.callback_contract.header) ->
                 error at
                   "Typed parameters (x : t) belong to the proofs of a spec functor's \
                    functions"
             | Ok _ | Error _ -> Ok ()
             end
         | _ -> Ok ()))
