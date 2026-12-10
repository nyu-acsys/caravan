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

type t = { owner : string option; spec : S.closure_spec }
(** A closure specification: the program's own, or one that the library module [owner]
    declares, whose producers the library verifies. *)

(** The name by which programs refer to the library module [id]. *)
let library_owner id =
  let name = Ident.name id in
  Option.value (String.chop_prefix name ~prefix:"Stdlib__") ~default:name

let apply_name { owner; spec } =
  apply_prefix
  ^ Option.value_map owner ~default:"" ~f:(fun m -> String.uncapitalize m ^ "_")
  ^ spec.closure_name.pid_str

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

(** The program's function applying the closure, at the place [at] after the program: a
    stub, whose contract is assumed, for a library's specification. *)
let definition ~(at : Location.t) ({ owner; spec } as declared) =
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
        ~attrs:
          (if Option.is_none owner then []
           else
             [
               Ast_helper.Attr.mk
                 (Location.mknoloc Library_functors.stub_attribute)
                 (Parsetree.PStr []);
             ])
        (Ast_helper.Pat.var ~loc:at (Location.mkloc (apply_name declared) at))
        function_;
    ]

(** The contract of the function applying the closure: the call clause, given that the
    closure satisfies the specification. *)
let contract ({ owner; spec } as declared) =
  let at = spec.closure_name.pid_loc in
  let h = header spec in
  let parameters = List.map spec.closure_params ~f:fst in
  let (closure, _), others = closure_parameter spec in
  let holds =
    let name =
      match owner with
      | None -> S.Qid spec.closure_name
      | Some m -> S.Qdot (S.Qid (S.mk_id ~loc:at m), spec.closure_name)
    in
    List.fold parameters ~init:(S.mk_term (Tvar name) at) ~f:(fun f x ->
        S.mk_term (Tapply (f, S.mk_term (Tvar (Qid x)) at)) at)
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
          hd_name = S.mk_id ~loc:h.hd_name.pid_loc (apply_name declared);
          hd_args = S.Lvar closure :: named;
          hd_implicit =
            List.map others ~f:(fun (x, typ) ->
                { S.implicit_name = x; implicit_type = Some typ; implicit_default = None })
            @ h.hd_implicit;
        };
    requires = holds :: spec.closure_contract.requires;
    (* A call clause states what it opens. *)
    opens = Some (Option.value spec.closure_contract.opens ~default:(at, []));
  }
  |> S.declare_implicit

(** [structure] and [proof] with the closure specifications of [proof] and [imported],
    those of library modules by their names, and the contracts of the functions applying
    closures. [text] is the program's. *)
let desugar ?(imported = []) ~text (structure : Parsetree.structure)
    (proof : S.proof_file) =
  let declared =
    List.map proof.closures ~f:(fun spec -> { owner = None; spec })
    @ List.map imported ~f:(fun (owner, spec) -> { owner = Some owner; spec })
  in
  match (declared, List.last structure) with
  | [], _ | _, None -> Ok (structure, proof, [])
  | declared, Some last ->
      let* () =
        Result.all_unit
          (List.map declared ~f:(fun { spec; _ } ->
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
      let placed = List.mapi declared ~f:(fun i declared -> (place (2 * i), declared)) in
      let definitions =
        List.map placed ~f:(fun (at, declared) -> definition ~at declared)
      in
      let contracts =
        List.map placed ~f:(fun (at, declared) ->
            let start = at.loc_end in
            let h = header declared.spec in
            {
              Annotation.text =
                Printf.sprintf "%s = %s %s"
                  (String.concat ~sep:", "
                     (List.map h.hd_ret ~f:(function S.Lvar x -> x.pid_str | _ -> "_")))
                  (apply_name declared)
                  (String.concat ~sep:" "
                     ((fst (fst (closure_parameter declared.spec))).S.pid_str
                    :: arguments declared.spec));
              loc = { loc_start = start; loc_end = start; loc_ghost = true };
              origin = None;
              outline = None;
              parsed = Some (contract declared);
            })
      in
      (* A library's specification is the library's predicate; the program's own are
         defined by the translation from its closure values. *)
      let functions =
        List.map proof.closures ~f:(fun spec ->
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
