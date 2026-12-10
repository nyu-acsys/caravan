(** Closure specifications. Each,
    [closure stream (self : 'a t) (s : 'a Seq.t) : r = s () ...], becomes the logical
    function [stream], whose definition the translation gives from the program's closure
    values, and the function [caravan_apply_stream s ()], appended to the program, whose
    contract is the call clause given [stream self s], with the other parameters implicit,
    and whose call of [s] the translation dispatches to the producers. Calls of closures
    are calls of it. *)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )

(** The prefix of the names of the functions that apply closures under a specification. *)
let apply_prefix = "caravan_apply_"

let apply_name (spec : S.closure_spec) = apply_prefix ^ spec.closure_name.pid_str

(** Whether [name] is a function applying closures under a specification. *)
let is_apply name = String.is_prefix name ~prefix:apply_prefix

(** The closure parameter of [spec], which its call clause applies, and the others. *)
let closure_parameter (spec : S.closure_spec) =
  let name = (Option.value_exn spec.closure_contract.header).hd_name.pid_str in
  List.partition_tf spec.closure_params ~f:(fun (x, _) -> String.equal x.S.pid_str name)
  |> fun (closure, others) -> (List.hd_exn closure, others)

let header (spec : S.closure_spec) = Option.value_exn spec.closure_contract.header

(** The arguments of the call clause, each named. *)
let arguments (spec : S.closure_spec) =
  List.mapi (header spec).hd_args ~f:(fun i -> function
    | S.Lunit _ -> "()"
    | Lvar x -> x.pid_str
    | Lwild | Lghost _ -> Printf.sprintf "caravan_argument_%d" i)

(** The program's function applying the closure, at the place [at] after the program. *)
let definition ~(at : Location.t) (spec : S.closure_spec) =
  let closure = (header spec).hd_name.pid_str in
  let parameter (x, typ) =
    Ast_helper.Pat.constraint_ ~loc:at
      (Ast_helper.Pat.var ~loc:at (Location.mkloc x.S.pid_str at))
      (Source_core.core_type ~at typ)
  in
  let argument x =
    if String.equal x "()" then
      Ast_helper.Pat.construct ~loc:at (Location.mkloc (Longident.Lident "()") at) None
    else Ast_helper.Pat.var ~loc:at (Location.mkloc x at)
  in
  let value x =
    if String.equal x "()" then
      Ast_helper.Exp.construct ~loc:at (Location.mkloc (Longident.Lident "()") at) None
    else Ast_helper.Exp.ident ~loc:at (Location.mkloc (Longident.Lident x) at)
  in
  (* Errors of the body, the conformance of the producers, are the call clause's. *)
  let clause =
    { (header spec).hd_name.pid_loc with loc_end = spec.closure_loc.loc_end }
  in
  let body =
    Ast_helper.Exp.apply ~loc:clause (value closure)
      (List.map (arguments spec) ~f:(fun x -> (Asttypes.Nolabel, value x)))
  in
  let function_ =
    Ast_helper.Exp.function_ ~loc:clause
      (List.map
         (parameter (fst (closure_parameter spec))
         :: List.map (arguments spec) ~f:argument)
         ~f:(fun pattern ->
           {
             Parsetree.pparam_loc = at;
             pparam_desc = Pparam_val (Nolabel, None, pattern);
           }))
      None (Pfunction_body body)
  in
  Ast_helper.Str.value ~loc:at Nonrecursive
    [
      Ast_helper.Vb.mk ~loc:clause
        (Ast_helper.Pat.var ~loc:at (Location.mkloc (apply_name spec) at))
        function_;
    ]

(** The contract of the function applying the closure: the call clause, given that the
    closure satisfies the specification. *)
let contract (spec : S.closure_spec) =
  let at = spec.closure_name.pid_loc in
  let h = header spec in
  let parameters = List.map spec.closure_params ~f:fst in
  let (closure, _), others = closure_parameter spec in
  let holds =
    S.mk_term
      (S.mk_op_apply spec.closure_name
         (List.map parameters ~f:(fun x -> S.mk_term (Tvar (Qid x)) at)))
      at
  in
  let named =
    List.map2_exn h.hd_args (arguments spec) ~f:(fun argument name ->
        match argument with
        | S.Lwild | Lghost _ -> S.Lvar (S.mk_id ~loc:at name)
        | Lunit _ | Lvar _ -> argument)
  in
  {
    spec.closure_contract with
    header =
      Some
        {
          h with
          hd_name = S.mk_id ~loc:h.hd_name.pid_loc (apply_name spec);
          hd_args = S.Lvar closure :: named;
          hd_implicit =
            List.map others ~f:(fun (x, typ) ->
                { S.implicit_name = x; implicit_type = Some typ; implicit_default = None })
            @ h.hd_implicit;
        };
    requires = holds :: spec.closure_contract.requires;
  }
  |> S.declare_implicit

(** [structure] and [proof] with the closure specifications of [proof], and the contracts
    of the functions applying closures. [text] is the program's. *)
let desugar ~text (structure : Parsetree.structure) (proof : S.proof_file) =
  match (proof.closures, List.last structure) with
  | [], _ | _, None -> Ok (structure, proof, [])
  | specs, Some last ->
      let* () =
        Result.all_unit
          (List.map specs ~f:(fun spec ->
               match spec.closure_contract.header with
               | Some h
                 when List.exists spec.closure_params ~f:(fun (x, _) ->
                          String.equal x.S.pid_str h.hd_name.pid_str) ->
                   Ok ()
               | _ ->
                   Error
                     (Report.error Type spec.closure_name.pid_loc
                        "A closure specification's call clause applies its last parameter")))
      in
      let past = { last.pstr_loc.loc_end with pos_cnum = String.length text } in
      let place offset =
        let at = { past with pos_cnum = past.pos_cnum + offset } in
        {
          Location.loc_start = at;
          loc_end = { at with pos_cnum = at.pos_cnum + 1 };
          loc_ghost = true;
        }
      in
      let placed = List.mapi specs ~f:(fun i spec -> (place (2 * i), spec)) in
      let definitions = List.map placed ~f:(fun (at, spec) -> definition ~at spec) in
      let contracts =
        List.map placed ~f:(fun (at, spec) ->
            let start = at.loc_end in
            let h = header spec in
            {
              Annotation.text =
                Printf.sprintf "%s = %s %s"
                  (String.concat ~sep:", "
                     (List.map h.hd_ret ~f:(function S.Lvar x -> x.pid_str | _ -> "_")))
                  (apply_name spec)
                  (String.concat ~sep:" "
                     ((fst (fst (closure_parameter spec))).S.pid_str :: arguments spec));
              loc = { loc_start = start; loc_end = start; loc_ghost = true };
              origin = None;
              outline = None;
              parsed = Some (contract spec);
            })
      in
      let functions =
        List.map specs ~f:(fun spec ->
            S.Proof_function
              {
                function_name = spec.closure_name;
                function_params = spec.closure_params;
                function_result =
                  PTtyapp (Qid (S.mk_id ~loc:spec.closure_name.pid_loc "bool"), []);
                function_recursive = false;
                function_variant = [];
                function_body = S.mk_term Ttrue spec.closure_loc;
              })
      in
      Ok
        ( structure @ definitions,
          { proof with declarations = functions @ proof.declarations },
          contracts )
