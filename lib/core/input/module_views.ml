(** Module views: a module with spec functors and no interface, [m.ml] with its [m.mlp],
    seen by a client as a library: its types, the [.mlp]'s module types, and its spec
    functors as functor signatures whose contracts are their outlines'. The view's items
    and annotations are at the [.mlp]'s locations. *)

open Base
module S = Caravan_spec.Spec_ast

let ( let* ) = Result.( >>= )

(** The place of [proof_file]'s start, a place for items without annotations. *)
let start proof_file : Location.t =
  let position =
    { Lexing.pos_fname = proof_file; pos_lnum = 1; pos_bol = 0; pos_cnum = 0 }
  in
  { loc_start = position; loc_end = position; loc_ghost = true }

(** The comment [(*@ text *)] whose text is the [.mlp]'s at [loc]. *)
let comment ~proof_text (loc : Location.t) =
  let text =
    String.sub proof_text ~pos:loc.loc_start.pos_cnum
      ~len:(loc.loc_end.pos_cnum - loc.loc_start.pos_cnum)
  in
  ( "@" ^ text,
    { loc with loc_start = { loc.loc_start with pos_cnum = loc.loc_start.pos_cnum - 3 } }
  )

(** The declaration [text] of a predicate, without the attribute that would need its body:
    blanked, so that its places stay those of the [.mlp]. *)
let abstract text =
  let attribute = "[@inline]" in
  match String.substr_index text ~pattern:attribute with
  | None -> text
  | Some index ->
      String.concat
        [
          String.prefix text index;
          String.make (String.length attribute) ' ';
          String.drop_prefix text (index + String.length attribute);
        ]

(** The OCaml type of [t], whose variables are named in [names]. *)
let rec core_type names (t : Types.type_expr) : Parsetree.core_type =
  let open Ast_helper in
  match Types.get_desc t with
  | Tvar _ | Tunivar _ ->
      let id = Types.get_id t in
      let name =
        match List.Assoc.find !names id ~equal:Int.equal with
        | Some name -> name
        | None ->
            let name = "v" ^ Int.to_string (List.length !names) in
            names := (id, name) :: !names;
            name
      in
      Typ.var name
  | Tarrow (label, argument, result, _) ->
      Typ.arrow label (core_type names argument) (core_type names result)
  | Ttuple elements ->
      Typ.tuple (List.map elements ~f:(fun (label, t) -> (label, core_type names t)))
  | Tconstr (path, arguments, _) ->
      Typ.constr
        (Location.mknoloc (Untypeast.lident_of_path path))
        (List.map arguments ~f:(core_type names))
  | Tpoly (t, []) -> core_type names t
  | _ -> Typ.any ()

(** The declarations of [structure]'s types, as a module without an interface exports
    them, at [loc]. *)
let types ~loc (structure : Parsetree.structure) =
  List.filter_map structure ~f:(fun item ->
      match item.pstr_desc with
      | Pstr_type (recursive, declarations) ->
          Some
            (Ast_helper.Sig.type_ ~loc recursive
               (List.map declarations ~f:(fun (d : Parsetree.type_declaration) ->
                    { d with ptype_loc = loc; ptype_name = { d.ptype_name with loc } })))
      | _ -> None)

(** The text range of the abstract declaration of [predicate] in the [.mlp]: from its
    line's first word to its parameters' end. *)
let predicate_range ~proof_text (predicate : S.predicate) : Location.t option =
  let name = predicate.pred_name.pid_loc in
  let from =
    let bol = name.loc_start.pos_bol in
    let rec skip i =
      if i < String.length proof_text && Char.is_whitespace proof_text.[i] then
        skip (i + 1)
      else i
    in
    skip bol
  in
  let stop =
    match predicate.pred_body with
    | None -> None
    | Some body ->
        Option.map
          (String.rindex_from proof_text (body.term_loc.loc_start.pos_cnum - 1) '=')
          ~f:(fun equals ->
            let rec back i =
              if i > from && Char.is_whitespace proof_text.[i - 1] then back (i - 1)
              else i
            in
            back equals)
  in
  Option.map stop ~f:(fun stop ->
      {
        name with
        loc_start = { name.loc_start with pos_cnum = from };
        loc_end = { name.loc_start with pos_cnum = stop };
      })

(** The signature of the spec functor [module_name] over [parameters], proving [outlines],
    with the predicates [declarations] declares, of the types [values] gives. *)
let functor_signature ~proof_text ~(module_name : S.id) ~parameters ~declarations
    ~outlines ~loc values =
  let open Ast_helper in
  let* predicates =
    Result.all
      (List.filter_map declarations ~f:(function
        | S.Proof_predicate predicate ->
            Some
              (match predicate_range ~proof_text predicate with
              | Some range ->
                  let text, at = comment ~proof_text range in
                  Ok (range, (abstract text, at))
              | None ->
                  Report.unsupported predicate.pred_name.pid_loc
                    "A declaration-only predicate of a spec functor")
        | _ -> None))
  in
  let* contracts =
    Result.all
      (List.map outlines ~f:(fun (outline : S.outline) ->
           match
             ( outline.outline_contract,
               List.Assoc.find values outline.outline_name.pid_str ~equal:String.equal )
           with
           | Some contract, Some typ ->
               let comment = comment ~proof_text contract in
               let at = { (snd comment) with loc_end = (snd comment).loc_start } in
               Ok
                 ( at,
                   Some
                     (Sig.value ~loc:at
                        (Val.mk ~loc:at
                           { txt = outline.outline_name.pid_str; loc = at }
                           (core_type (ref []) typ))),
                   comment )
           | None, _ ->
               Report.unsupported outline.outline_loc
                 "A spec functor's proof without a contract in an imported module"
           | _, None ->
               Report.unsupported outline.outline_loc
                 "A spec functor's proof of a function it does not define"))
  in
  let items =
    List.map predicates ~f:(fun (range, comment) -> (range, None, comment)) @ contracts
    |> List.sort ~compare:(fun ((a : Location.t), _, _) ((b : Location.t), _, _) ->
        Int.compare a.loc_start.pos_cnum b.loc_start.pos_cnum)
  in
  let body = Mty.signature ~loc (List.filter_map items ~f:(fun (_, item, _) -> item)) in
  let* typ =
    match parameters with
    | [ S.Proof_named_parameter (parameter, interface) ] ->
        Ok
          (Mty.functor_ ~loc
             (Named
                ( { txt = Some parameter.pid_str; loc = parameter.pid_loc },
                  Mty.ident ~loc:(S.qualid_loc interface)
                    (Spec_functors.qualid_name interface) ))
             body)
    | _ ->
        Report.unsupported module_name.pid_loc
          "An imported spec functor other than of one named parameter"
  in
  Ok
    ( Sig.module_ ~loc (Md.mk ~loc { txt = Some module_name.pid_str; loc } typ),
      List.map items ~f:(fun (_, _, comment) -> comment) )

(** The values of the functor [name] in [typed], with their types. *)
let functor_values (typed : Typedtree.structure) name =
  List.find_map typed.str_items ~f:(fun item ->
      match item.str_desc with
      | Tstr_module { mb_id = Some id; mb_expr; _ } when String.equal (Ident.name id) name
        ->
          let rec values : Types.module_type -> _ = function
            | Mty_functor (_, result) -> values result
            | Mty_signature signature ->
                List.filter_map signature ~f:(function
                  | Types.Sig_value (id, value, _) -> Some (Ident.name id, value.val_type)
                  | _ -> None)
            | Mty_ident _ | Mty_alias _ -> []
          in
          Some (values mb_expr.mod_type)
      | _ -> None)
  |> Option.value ~default:[]

(** The view of [structure] with the proof [declarations] of [proof_file], typed in [env]:
    [None] without spec functors. *)
let view ~env ~proof_file ~proof_text (structure : Parsetree.structure)
    (declarations : S.proof_decl list) =
  let functors = Spec_functors.spec_functors structure declarations in
  if List.is_empty functors then Ok None
  else
    let* synthesized, _ =
      Spec_functors.synthesize ~env ~proof_text structure declarations
    in
    let typed, _, _, _, _ = Typemod.type_structure env synthesized in
    let loc = start proof_file in
    let module_types, module_type_comments =
      List.unzip
        (List.filter_map declarations ~f:(function
          | S.Proof_module_type { module_type_name; module_type_items; module_type_loc }
            as declaration ->
              let item =
                Spec_functors.module_type ~module_type_name ~items:module_type_items
                  ~loc:module_type_loc
              in
              begin match item.pstr_desc with
              | Pstr_modtype declaration' ->
                  Some
                    ( Ast_helper.Sig.modtype ~loc:module_type_loc declaration',
                      List.map
                        (Spec_functors.signature_annotations ~proof_text [ declaration ])
                        ~f:(fun annotation ->
                          comment ~proof_text annotation.Annotation.loc) )
              | _ -> None
              end
          | _ -> None))
    in
    let* functor_items =
      Result.all
        (List.filter_map declarations ~f:(function
          | S.Proof_module
              {
                module_name;
                module_parameters = _ :: _ as parameters;
                module_declarations;
                module_outlines;
                module_loc;
              }
            when List.exists functors ~f:(fun ((name : S.id), _, _) ->
                     String.equal name.pid_str module_name.pid_str) ->
              Some
                (functor_signature ~proof_text ~module_name ~parameters
                   ~declarations:module_declarations ~outlines:module_outlines
                   ~loc:module_loc
                   (functor_values typed module_name.pid_str))
          | _ -> None))
    in
    let signature = types ~loc structure @ module_types @ List.map functor_items ~f:fst in
    let comments =
      List.concat module_type_comments @ List.concat_map functor_items ~f:snd
    in
    Ok
      (Some
         {
           Source_core.signature;
           typed_signature = None;
           interface_comments = comments;
           scope =
             {
               location =
                 {
                   loc with
                   loc_end =
                     {
                       loc.loc_end with
                       pos_cnum = String.length proof_text;
                       pos_lnum = 1 + String.count proof_text ~f:(Char.equal '\n');
                     };
                   loc_ghost = false;
                 };
             };
         })
