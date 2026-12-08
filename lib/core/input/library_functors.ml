(** Library functors: a functor that a library interface declares becomes a trusted stub
    of the source,
    [module Lib__F = struct open Lib module F (I : S) : sig ... end = struct ... end end],
    whose signature, at the interface's locations, keeps its contracts and whose abstract
    predicates the source's proof declares. *)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )
let unsupported = Report.unsupported

(** The attribute of a stub's functions: trusted, without a warning. *)
let stub_attribute = "caravan.stub"

let is_stub (binding : Typedtree.value_binding) =
  List.exists binding.vb_attributes ~f:(fun attribute ->
      String.equal attribute.attr_name.txt stub_attribute)

let same_functor (a, b) (c, d) = String.equal a c && String.equal b d
let stub_name ~library functor_name = library ^ "__" ^ functor_name

(** The functor declarations of [signature], by name. *)
let functors (signature : Parsetree.signature) =
  List.filter_map signature ~f:(fun (item : Parsetree.signature_item) ->
      match item.psig_desc with
      | Psig_module
          ({
             pmd_name = { txt = Some name; _ };
             pmd_type = { pmty_desc = Pmty_functor _; _ };
             _;
           } as declaration) ->
          Some (name, declaration)
      | _ -> None)

(** The library functors that [structure] names, as [(library, functor)]. *)
let used (structure : Parsetree.structure) =
  let found = ref [] in
  let iterator =
    {
      Ast_iterator.default_iterator with
      module_expr =
        (fun self expression ->
          begin match expression.pmod_desc with
          | Pmod_ident { txt = Ldot ({ txt = Lident library; _ }, { txt = name; _ }); _ }
            ->
              found := (library, name) :: !found
          | _ -> ()
          end;
          Ast_iterator.default_iterator.module_expr self expression);
    }
  in
  iterator.structure iterator structure;
  List.dedup_and_sort !found ~compare:(fun (a, b) (c, d) ->
      match String.compare a c with 0 -> String.compare b d | n -> n)

(** The labels of the parameters of the type [t]. *)
let rec labels (t : Parsetree.core_type) =
  match t.ptyp_desc with
  | Ptyp_arrow (label, _, result) -> label :: labels result
  | _ -> []

let ghost (loc : Location.t) = { loc with loc_start = loc.loc_end; loc_ghost = true }

(** The stub of the value [v]: of its type, never returning, its parameters named as
    [names], those of its contract's header, gives them. *)
let stub_value ~names (v : Parsetree.value_description) =
  let open Ast_helper in
  let loc = ghost v.pval_loc in
  let never = Exp.assert_ ~loc (Exp.construct ~loc { txt = Lident "false"; loc } None) in
  let parameter index label =
    let pattern =
      match Option.join (List.nth names index) with
      | Some name -> Pat.var ~loc { txt = name; loc }
      | None -> Pat.any ~loc ()
    in
    { Parsetree.pparam_loc = loc; pparam_desc = Pparam_val (label, None, pattern) }
  in
  let body =
    match labels v.pval_type with
    | [] -> never
    | labels ->
        Exp.function_ ~loc (List.mapi labels ~f:parameter) None (Pfunction_body never)
  in
  Str.value ~loc Nonrecursive
    [
      Vb.mk ~loc
        ~attrs:[ Attr.mk ~loc { txt = stub_attribute; loc } (PStr []) ]
        (Pat.constraint_ ~loc (Pat.var ~loc v.pval_name) v.pval_type)
        body;
    ]

(** The stub module of the functor [declaration] of [library], and the source proof's
    module declaring its predicates, given by [comments]. *)
let stub ~library ~name (declaration : Parsetree.module_declaration) comments =
  let open Ast_helper in
  let loc = declaration.pmd_loc in
  let* parameter, result =
    match declaration.pmd_type.pmty_desc with
    | Pmty_functor
        ( (Named
             ( { txt = Some parameter; loc = parameter_loc },
               { pmty_desc = Pmty_ident interface; _ } ) as named),
          ({ pmty_desc = Pmty_signature items; _ } as result) ) ->
        Ok ((named, (parameter, parameter_loc, interface)), (result, items))
    | _ ->
        unsupported loc
          "A library functor other than of one named parameter to a signature"
  in
  let named, (parameter, parameter_loc, interface) = parameter in
  let result, items = result in
  let annotations = Annotation.of_comments comments in
  (* The names of the parameters of the contract following [v], before [next]. *)
  let header_names (v : Parsetree.value_description) next =
    let follows (a : Annotation.t) =
      Poly.equal (Annotation.kind a) Annotation.Contract
      && Declaration_scope.following ~item_loc:v.pval_loc ~next a.loc
    in
    match List.find annotations ~f:follows with
    | None -> Ok []
    | Some annotation ->
        let* contract = Annotation.contract annotation in
        Ok
          (Option.value_map contract.header ~default:[] ~f:(fun h ->
               List.map h.S.hd_args ~f:(function
                 | S.Lvar id -> Some id.pid_str
                 | Lwild | Lunit _ | Lghost _ -> None)))
  in
  let nexts =
    List.map (List.drop items 1) ~f:(fun (next : Parsetree.signature_item) ->
        Some next.psig_loc)
    @ [ None ]
  in
  let* stubs =
    Result.all
      (List.map2_exn items nexts ~f:(fun (item : Parsetree.signature_item) next ->
           match item.psig_desc with
           | Psig_value v ->
               let* names = header_names v next in
               Ok (stub_value ~names v)
           | _ -> unsupported item.psig_loc "A library functor's item other than a value"))
  in
  let functor_ =
    Mod.functor_ ~loc named
      (Mod.constraint_ ~loc (Mod.structure ~loc:(ghost loc) stubs) result)
  in
  let stub_module = stub_name ~library name in
  let item =
    Str.module_ ~loc
      (Mb.mk ~loc
         { txt = Some stub_module; loc }
         (Mod.structure ~loc
            [
              Str.open_ ~loc (Opn.mk ~loc (Mod.ident ~loc { txt = Lident library; loc }));
              Str.module_ ~loc (Mb.mk ~loc { txt = Some name; loc } functor_);
            ]))
  in
  let* predicates =
    Result.all
      (List.filter_map (Annotation.of_comments comments) ~f:(fun annotation ->
           if Annotation.predicate_declaration ~interface:true annotation then
             Some
               (let* predicate = Annotation.predicate annotation in
                match predicate.pred_body with
                | None -> Ok (S.Proof_predicate predicate)
                | Some _ ->
                    unsupported annotation.loc
                      "A predicate of a library functor with a definition")
           else None))
  in
  let rec qualid : Longident.t -> S.qualid option = function
    | Lident x -> Some (Qid (S.mk_id ~loc:interface.loc x))
    | Ldot (prefix, { txt = x; _ }) ->
        Option.map (qualid prefix.txt) ~f:(fun q ->
            S.Qdot (q, S.mk_id ~loc:interface.loc x))
    | Lapply _ -> None
  in
  let* interface_qualid =
    Option.value_map (qualid interface.txt)
      ~default:(unsupported interface.loc "An applied module path") ~f:(fun q -> Ok q)
  in
  let proof =
    S.Proof_module
      {
        module_name = S.mk_id ~loc stub_module;
        module_parameters = [];
        module_declarations =
          [
            Proof_module
              {
                module_name = S.mk_id ~loc name;
                module_parameters =
                  [
                    Proof_named_parameter
                      (S.mk_id ~loc:parameter_loc parameter, interface_qualid);
                  ];
                module_declarations = predicates;
                module_outlines = [];
                module_loc = loc;
              };
          ];
        module_outlines = [];
        module_loc = loc;
      }
  in
  Ok (item, proof)

(** References to [library]'s functors in [stubbed] go to their stubs. *)
let retarget ~stubbed (structure : Parsetree.structure) =
  let mapper =
    {
      Ast_mapper.default_mapper with
      module_expr =
        (fun self expression ->
          match expression.pmod_desc with
          | Pmod_ident
              ({
                 txt =
                   Ldot
                     ( { txt = Lident library; loc = library_loc },
                       ({ txt = name; _ } as f) );
                 _;
               } as id)
            when List.mem stubbed (library, name) ~equal:same_functor ->
              {
                expression with
                pmod_desc =
                  Pmod_ident
                    {
                      id with
                      txt =
                        Ldot
                          ( { txt = Lident (stub_name ~library name); loc = library_loc },
                            f );
                    };
              }
          | _ -> Ast_mapper.default_mapper.module_expr self expression);
    }
  in
  mapper.structure mapper structure

type library = { name : string; file : string; interface : Source_core.interface }

(** [libraries] without their functors, whose stubs [structure] uses instead: the stubs,
    the proof declarations of their predicates, the comments of their signatures and the
    files they are in. *)
let synthesize (libraries : library list) (structure : Parsetree.structure) =
  let used = used structure in
  let within (declaration : Parsetree.module_declaration) (_, (loc : Location.t)) =
    loc.loc_start.pos_cnum >= declaration.pmd_loc.loc_start.pos_cnum
    && loc.loc_end.pos_cnum <= declaration.pmd_loc.loc_end.pos_cnum
  in
  let* stubs =
    Result.all
      (List.concat_map libraries ~f:(fun library ->
           List.filter_map (functors library.interface.signature)
             ~f:(fun (name, declaration) ->
               if List.mem used (library.name, name) ~equal:same_functor then
                 let comments =
                   List.filter library.interface.interface_comments
                     ~f:(within declaration)
                 in
                 Some
                   (let* item, proof =
                      stub ~library:library.name ~name declaration comments
                    in
                    Ok ((library.name, name), item, proof, comments, library.file))
               else None)))
  in
  let libraries =
    List.map libraries ~f:(fun library ->
        let declarations = List.map (functors library.interface.signature) ~f:snd in
        let functor_item (item : Parsetree.signature_item) =
          match item.psig_desc with
          | Psig_module declaration ->
              List.exists declarations ~f:(phys_equal declaration)
          | _ -> false
        in
        {
          library with
          interface =
            {
              library.interface with
              signature = List.filter library.interface.signature ~f:(Fn.non functor_item);
              interface_comments =
                List.filter library.interface.interface_comments ~f:(fun comment ->
                    not (List.exists declarations ~f:(fun d -> within d comment)));
            };
        })
  in
  let stubbed = List.map stubs ~f:(fun (used, _, _, _, _) -> used) in
  Ok
    ( libraries,
      List.map stubs ~f:(fun (_, item, _, _, _) -> item) @ retarget ~stubbed structure,
      List.map stubs ~f:(fun (_, _, proof, _, _) -> proof),
      List.concat_map stubs ~f:(fun (_, _, _, comments, _) -> comments),
      List.dedup_and_sort ~compare:String.compare
        (List.map stubs ~f:(fun (_, _, _, _, file) -> file)) )
