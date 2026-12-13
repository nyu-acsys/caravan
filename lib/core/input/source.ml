(** An OCaml implementation, parsed and type-checked by the compiler's own front end, with
    its interface and proof, if there are any: [f.mli] and [f.mlp] next to [f.ml]. *)

open Base
include Source_core

let map_resource_types = Source_type_map.resource
let map_field_types = Source_type_map.field

let annotation_env ?at source lexical_env =
  let source_modules =
    source_module_ids source.typed
    @ List.concat_map source.proof_scopes.scopes ~f:(fun scope ->
        source_module_ids scope.Proof_scopes.structure)
  in
  let env = add_spec_bindings ~source_modules source.spec_bindings lexical_env in
  let contains = Declaration_scope.contains in
  let same_declaration a b = (not (Poly.equal a Location.none)) && Poly.equal a b in
  let previous_summary = function
    | Env.Env_empty -> None
    | Env_value (previous, _, _)
    | Env_type (previous, _, _)
    | Env_module (previous, _, _, _)
    | Env_modtype (previous, _, _)
    | Env_extension (previous, _, _)
    | Env_class (previous, _, _)
    | Env_cltype (previous, _, _)
    | Env_open (previous, _)
    | Env_not_aliasable (previous, _)
    | Env_constraints (previous, _)
    | Env_copy_types previous
    | Env_persistent (previous, _)
    | Env_value_unbound (previous, _, _)
    | Env_module_unbound (previous, _, _) ->
        Some previous
  in
  let rec matching_module name loc (summary : Env.summary) =
    match summary with
    | Env_module (_, id, _, declaration)
      when String.equal (Ident.name id) name && same_declaration loc declaration.md_loc ->
        Some (Path.Pident id)
    | _ -> Option.bind (previous_summary summary) ~f:(matching_module name loc)
  in
  let rec matching_type name loc (summary : Env.summary) =
    match summary with
    | Env_type (_, id, declaration)
      when String.equal (Ident.name id) name && same_declaration loc declaration.type_loc
      ->
        Some (Path.Pident id)
    | _ -> Option.bind (previous_summary summary) ~f:(matching_type name loc)
  in
  match at with
  | None -> env
  | Some at ->
      let scope =
        List.filter source.proof_scopes.scopes ~f:(fun scope ->
            contains scope.Proof_scopes.source_location at)
        |> List.max_elt ~compare:(fun a b ->
            Int.compare
              (List.length a.Proof_scopes.namespace)
              (List.length b.Proof_scopes.namespace))
      in
      Option.value_map scope ~default:env ~f:(fun scope ->
          let bindings =
            specification_bindings scope.structure.str_final_env scope.environment
          in
          let parameter_projection =
            List.filter_map scope.parameters ~f:(function
              | Named (Some parameter, _, _) ->
                  begin try
                    let original =
                      Env.find_module (Pident parameter) scope.structure.str_final_env
                    in
                    Option.bind
                      (matching_module (Ident.name parameter) original.md_loc
                         (Env.summary lexical_env))
                      ~f:(fun path ->
                        Option.some_if
                          (not (Path.same path (Pident parameter)))
                          (parameter, path))
                  with Stdlib.Not_found -> None
                  end
              | Unit | Named (None, _, _) -> None)
          in
          let substitution, changed =
            let substitution =
              List.fold parameter_projection ~init:Subst.identity
                ~f:(fun substitution (parameter, path) ->
                  Subst.add_module parameter path substitution)
            in
            List.fold
              (source_type_ids scope.structure)
              ~init:(substitution, not (List.is_empty parameter_projection))
              ~f:(fun (substitution, changed) (id, name) ->
                try
                  let original =
                    Env.find_type (Pident id) scope.structure.str_final_env
                  in
                  begin match
                    matching_type name original.type_loc (Env.summary lexical_env)
                  with
                  | Some path when not (Path.same path (Pident id)) ->
                      (Subst.add_type id path substitution, true)
                  | Some _ | None -> (substitution, changed)
                  end
                with Stdlib.Not_found -> (substitution, changed))
          in
          let bindings =
            if not changed then bindings
            else
              List.map bindings ~f:(function
                | Types.Sig_type (id, declaration, rec_status, visibility) ->
                    Types.Sig_type
                      ( id,
                        Subst.type_declaration substitution declaration,
                        rec_status,
                        visibility )
                | Sig_value (id, description, visibility) ->
                    Sig_value
                      (id, Subst.value_description substitution description, visibility)
                | Sig_module (id, presence, declaration, rec_status, visibility) ->
                    Sig_module
                      ( id,
                        presence,
                        Subst.module_declaration Keep substitution declaration,
                        rec_status,
                        visibility )
                | Sig_modtype (id, declaration, visibility) ->
                    Sig_modtype
                      ( id,
                        Subst.modtype_declaration Keep substitution declaration,
                        visibility )
                | item -> item)
          in
          add_spec_bindings ~source_modules bindings env)

let project_ghost_parameter source ~original ~target lexical_env =
  let resources =
    List.filter source.proof_resources ~f:(fun resource ->
        resource.resource_abstract
        &&
        match resource.resource_path with
        | Path.Pdot (Pident parameter, _) -> Ident.same parameter original
        | Pident _ | Pdot _ | Papply _ | Pextra_ty _ -> false)
  in
  match resources with
  | [] -> Ok lexical_env
  | first :: _ ->
      let at = first.resource_at in
      let error message = Error (Report.error Type at message) in
      let compiler f =
        try Ok (f ())
        with exn ->
          Error
            (Option.value (Report.of_exn exn)
               ~default:(Report.error Type at (Stdlib.Printexc.to_string exn)))
      in
      let* scope =
        match
          List.find source.proof_scopes.scopes ~f:(fun scope ->
              List.exists scope.Proof_scopes.parameters ~f:(function
                | Typedtree.Named (Some id, _, _) -> Ident.same id original
                | Unit | Named (None, _, _) -> false))
        with
        | Some scope -> Ok scope
        | None -> error "The abstract proof parameter has no source scope"
      in
      let* original_signature =
        let* module_type =
          compiler (fun () ->
              let declaration = Env.find_module (Pident original) scope.environment in
              Mtype.scrape scope.environment declaration.md_type)
        in
        match module_type with
        | Mty_signature members -> Ok members
        | Mty_ident _ | Mty_functor _ | Mty_alias _ ->
            error "The abstract proof parameter has no signature"
      in
      let names = List.map resources ~f:(fun resource -> resource.resource_name) in
      let ghost_members =
        List.filter original_signature ~f:(function
          | Types.Sig_module (id, _, _, _, _) ->
              List.mem names (Ident.name id) ~equal:String.equal
          | _ -> false)
      in
      let* () =
        if List.length ghost_members = List.length resources then Ok ()
        else error "An abstract proof module is missing from its parameter signature"
      in
      let* lexical_env =
        compiler (fun () ->
            List.fold resources ~init:lexical_env ~f:(fun env resource ->
                List.fold resource.resource_type_members ~init:env
                  ~f:(fun env (_, id, declaration) ->
                    Env.add_type ~check:false id declaration env)))
      in
      let* target_declaration =
        compiler (fun () -> Env.find_module (Pident target) lexical_env)
      in
      let* target_signature =
        let* module_type =
          compiler (fun () -> Mtype.scrape lexical_env target_declaration.md_type)
        in
        match module_type with
        | Mty_signature members -> Ok members
        | Mty_ident _ | Mty_functor _ | Mty_alias _ ->
            error "The specialized proof parameter has no signature"
      in
      let target_signature =
        List.filter target_signature ~f:(function
          | Types.Sig_module (id, _, _, _, _) ->
              not (List.mem names (Ident.name id) ~equal:String.equal)
          | _ -> true)
      in
      compiler (fun () ->
          Env.add_module_declaration ~check:false target Mp_present
            {
              target_declaration with
              md_type = Mty_signature (target_signature @ ghost_members);
            }
            lexical_env)

type read = string -> string option
(** The text of a file, if it exists: on disk, or embedded, as the standard library's. *)

let disk file =
  if Stdlib.Sys.file_exists file then Some (Stdio.In_channel.read_all file) else None

(** The file next to [file] with the extension [ext] instead of its own, with its text, if
    it exists. *)
let sibling ~(read : read) file ext =
  let other = Stdlib.Filename.remove_extension file ^ ext in
  Option.map (read other) ~f:(fun text -> (other, text))

(** The companion proof file of [file], with its text: its [.mlp] file, or else its legacy
    [.proof] file. *)
let companion_proof ~read file =
  match
    (sibling ~read file proof_extension, sibling ~read file legacy_proof_extension)
  with
  | Some (current, _), Some (legacy, _) ->
      Error
        (Report.error Type (file_start legacy)
           (Printf.sprintf "Both %s and %s exist; rename or remove %s" current legacy
              legacy))
  | Some proof, None | None, Some proof -> Ok (Some proof)
  | None, None -> Ok None

let lexbuf_of file =
  let lexbuf = Lexing.from_string (Stdio.In_channel.read_all file) in
  Location.init lexbuf file;
  lexbuf

(** An interface source, parsed with its annotation locations. *)
let parse_interface ~file text =
  let lexbuf = Lexing.from_string text in
  Location.init lexbuf file;
  Location.input_name := file;
  Lexer.init ();
  let signature = Parse.interface lexbuf in
  {
    signature;
    typed_signature = None;
    interface_comments = Lexer.comments ();
    scope = Declaration_scope.of_lexbuf ~file lexbuf;
  }

let load_interface file = parse_interface ~file (Stdio.In_channel.read_all file)

(** Uses OCaml's inclusion checker before specializing the implementation. *)
let check_interface env signature interface =
  try
    let declared = Typemod.type_interface env interface.signature in
    Includemod.check_implementation env signature declared.sig_type;
    Ok { interface with typed_signature = Some declared }
  with exn -> (
    match Report.of_exn exn with
    | Some error ->
        let loc =
          match interface.signature with
          | item :: _ when error.loc.loc_start.pos_lnum <= 0 -> item.psig_loc
          | _ -> error.loc
        in
        Error { error with loc }
    | None ->
        let loc =
          match interface.signature with
          | item :: _ -> item.psig_loc
          | [] -> Location.none
        in
        Error (Report.error Type loc (Stdlib.Printexc.to_string exn)))

(** The proof source, parsed with its original locations. *)
let parse_proof ~file text : (S.proof_file, Report.error) Result.t =
  let lexbuf = Lexing.from_string text in
  Location.init lexbuf file;
  let lexeme_loc () =
    {
      Location.loc_start = Lexing.lexeme_start_p lexbuf;
      loc_end = Lexing.lexeme_end_p lexbuf;
      loc_ghost = false;
    }
  in
  try Ok (Caravan_spec.Spec_parser.proof Caravan_spec.Spec_lexer.token lexbuf) with
  | Caravan_spec.Spec_lexer.Error (loc, message) ->
      Error (Report.error Syntax loc message)
  | Caravan_spec.Spec_parser.Error ->
      Error (Report.error Syntax (lexeme_loc ()) "Syntax error")
  | Caravan_spec.Spec_ast.Syntax_error (loc, message) ->
      Error (Report.error Syntax loc message)

let load_proof (file, text) = parse_proof ~file text

(** Parsed sources are reusable; typed signatures belong to each compiler environment. *)
let standard_interface_sources =
  lazy
    (List.map Stdlib_sources.sources ~f:(fun (name, text) ->
         let file = "caravan/stdlib/" ^ String.uncapitalize name ^ ".mli" in
         (name, parse_interface ~file text)))

(** Trusted contract subsets checked against the compiler's actual standard library, with
    their models and lemmas assumed: [--check-stdlib] checks them. *)
let standard_interfaces env =
  List.map (Lazy.force standard_interface_sources) ~f:(fun (name, library) ->
      let path, _ =
        Env.find_module_by_name
          (Ldot (Location.mknoloc (Longident.Lident "Stdlib"), Location.mknoloc name))
          env
      in
      let path = Env.normalize_module_path None env path in
      let declaration = Env.find_module path env in
      let* library_id =
        match path with
        | Pident id -> Ok id
        | Pdot _ | Papply _ | Pextra_ty _ ->
            Error
              (Report.error Type library.scope.location
                 ("The standard library module " ^ name ^ " has no persistent identity"))
      in
      let* actual =
        match Mtype.scrape env declaration.md_type with
        | Mty_signature signature -> Ok signature
        | Mty_ident _ | Mty_functor _ | Mty_alias _ ->
            Error
              (Report.error Type library.scope.location
                 ("The standard library module " ^ name ^ " has no signature"))
      in
      let* library = check_interface env actual library in
      let* library_proof =
        match List.Assoc.find Stdlib_sources.proofs name ~equal:String.equal with
        | None -> Ok None
        | Some proof_text ->
            let proof_file =
              "caravan/stdlib/" ^ String.uncapitalize name ^ proof_extension
            in
            let* proof = parse_proof ~file:proof_file proof_text in
            let* () =
              match proof.outlines with
              | [] -> Ok ()
              | outline :: _ ->
                  Report.unsupported outline.outline_loc
                    "An implementation outline in a standard-library proof"
            in
            Ok
              (Some
                 {
                   proof_module = name;
                   proof_owner = None;
                   proof_file;
                   proof_text;
                   proof_declarations = proof.declarations;
                 })
      in
      Ok
        {
          library_name = "Caravan_stdlib_" ^ String.uncapitalize name;
          library_id;
          library;
          library_proof;
        })
  |> Result.all

(** Links the type variables of [impl], the type of a value, to what they stand for in
    [iface], the type its interface gives it, expanding abbreviations as needed. *)
let rec specialize env (impl : Types.type_expr) (iface : Types.type_expr) =
  let expanded t =
    let t' = Ctype.expand_head env t in
    Option.some_if (not (Types.eq_type t t')) t'
  in
  match (Types.get_desc impl, Types.get_desc iface) with
  | Tpoly (impl, []), _ -> specialize env impl iface
  | _, Tpoly (iface, []) -> specialize env impl iface
  | Tvar _, _ -> if not (Types.eq_type impl iface) then Types.link_type impl iface
  | Tarrow (_, a, r, _), Tarrow (_, a', r', _) ->
      specialize env a a';
      specialize env r r'
  | Ttuple ts, Ttuple ts' when List.length ts = List.length ts' ->
      List.iter2_exn ts ts' ~f:(fun (_, t) (_, t') -> specialize env t t')
  | Tconstr (p, args, _), Tconstr (p', args', _)
    when Path.same
           (Env.normalize_type_path None env p)
           (Env.normalize_type_path None env p')
         && List.length args = List.length args' ->
      List.iter2_exn args args' ~f:(specialize env)
  | _ ->
      begin match (expanded iface, expanded impl) with
      | Some iface, _ -> specialize env impl iface
      | None, Some impl -> specialize env impl iface
      | None, None -> ()
      end

(** Specializes the values of [typed] to the types that [interface] gives them: the
    translation is monomorphic, and an interface fixes the types of the values it
    declares. *)
let specialize_to_interface _env (typed : Typedtree.structure)
    (interface : interface option) =
  let exported_value signature name =
    List.find_map signature ~f:(function
      | Types.Sig_value (id, description, Exported) when String.equal (Ident.name id) name
        ->
          Some (id, description)
      | _ -> None)
  in
  let exported_type signature name =
    List.find_map signature ~f:(function
      | Types.Sig_type (id, _, _, Exported) when String.equal (Ident.name id) name ->
          Some id
      | _ -> None)
  in
  let exported_module signature name =
    List.find_map signature ~f:(function
      | Types.Sig_module (id, _, declaration, _, Exported)
        when String.equal (Ident.name id) name ->
          Some (id, declaration)
      | _ -> None)
  in
  let rec structure signature_env substitution (typed : Typedtree.structure) signature =
    let signature_env = Env.add_signature signature signature_env in
    let substitution =
      List.fold signature ~init:substitution ~f:(fun substitution -> function
        | Types.Sig_type (id, _, _, Exported) ->
            Option.value_map
              (exported_type typed.str_type (Ident.name id))
              ~default:substitution
              ~f:(fun body -> Subst.add_type id (Pident body) substitution)
        | Sig_module (id, _, _, _, Exported) ->
            Option.value_map
              (exported_module typed.str_type (Ident.name id))
              ~default:substitution
              ~f:(fun (body, _) -> Subst.add_module id (Pident body) substitution)
        | _ -> substitution)
    in
    List.iter typed.str_items ~f:(fun item ->
        match item.str_desc with
        | Tstr_value (_, bindings) ->
            List.iter bindings ~f:(fun (vb : Typedtree.value_binding) ->
                match vb.vb_pat.pat_desc with
                | Tpat_var (id, _, _) ->
                    begin match exported_value signature (Ident.name id) with
                    | Some (_, description) ->
                        specialize typed.str_final_env vb.vb_expr.exp_type
                          (Subst.type_expr substitution description.val_type)
                    | None -> ()
                    end
                | _ -> ())
        | Tstr_module { mb_id = Some id; mb_expr; _ } ->
            begin match
              ( exported_module typed.str_type (Ident.name id),
                exported_module signature (Ident.name id) )
            with
            | Some (exported, _), Some (_, declaration) when Ident.same exported id ->
                view signature_env substitution mb_expr declaration.md_type
            | _ -> ()
            end
        | _ -> ())
  and view signature_env substitution (body : Typedtree.module_expr) signature =
    match body.mod_desc with
    | Tmod_constraint (body, _, _, _) -> view signature_env substitution body signature
    | Tmod_structure typed ->
        begin match Mtype.scrape signature_env signature with
        | Mty_signature signature -> structure signature_env substitution typed signature
        | Mty_ident _ | Mty_functor _ | Mty_alias _ -> ()
        end
    | Tmod_ident _ | Tmod_functor _ | Tmod_apply _ | Tmod_apply_unit _ | Tmod_unpack _ ->
        ()
  in
  let rec constraints (typed : Typedtree.structure) =
    List.iter typed.str_items ~f:(fun item ->
        match item.str_desc with
        | Tstr_module binding -> module_constraints binding.mb_expr
        | _ -> ())
  and module_constraints (body : Typedtree.module_expr) =
    match body.mod_desc with
    | Tmod_constraint (inner, signature, _, _) ->
        module_constraints inner;
        view body.mod_env Subst.identity inner signature
    | Tmod_structure typed -> constraints typed
    | Tmod_ident _ | Tmod_functor _ | Tmod_apply _ | Tmod_apply_unit _ | Tmod_unpack _ ->
        ()
  in
  constraints typed;
  Option.iter interface ~f:(fun interface ->
      Option.iter interface.typed_signature ~f:(fun declared ->
          structure declared.sig_final_env Subst.identity typed declared.sig_type))

(** The path of the file [f] in [dir], with forward slashes, as in diagnostics. *)
let source_path dir f =
  let path = Stdlib.Filename.concat dir f in
  if Stdlib.Sys.win32 then String.tr path ~target:'\\' ~replacement:'/' else path

(** The interfaces without an implementation next to them in [file]'s directory, then in
    [include_dirs] in order, each the first of its module's name; not [file]'s own. *)
let library_files ~include_dirs file =
  let own = Stdlib.Filename.(remove_extension (basename file)) in
  let in_dir dir =
    List.filter_map
      (List.sort (Array.to_list (Stdlib.Sys.readdir dir)) ~compare:String.compare)
      ~f:(fun f ->
        let base = Stdlib.Filename.remove_extension f in
        let path = source_path dir f in
        Option.some_if
          (Stdlib.Filename.check_suffix f ".mli"
          && (not (String.equal base own))
          && not (Stdlib.Sys.file_exists (Stdlib.Filename.concat dir (base ^ ".ml"))))
          path)
  in
  List.concat_map (Stdlib.Filename.dirname file :: include_dirs) ~f:in_dir
  |> List.stable_dedup ~compare:(fun f g ->
      String.compare Stdlib.Filename.(basename f) Stdlib.Filename.(basename g))

(** The modules with a proof and no interface in [file]'s directory, then in
    [include_dirs]: their implementations, not [file]'s own. *)
let view_files ~include_dirs file =
  let own = Stdlib.Filename.(remove_extension (basename file)) in
  let in_dir dir =
    List.filter_map
      (List.sort (Array.to_list (Stdlib.Sys.readdir dir)) ~compare:String.compare)
      ~f:(fun f ->
        let base = Stdlib.Filename.remove_extension f in
        let exists ext =
          Stdlib.Sys.file_exists (Stdlib.Filename.concat dir (base ^ ext))
        in
        Option.some_if
          (Stdlib.Filename.check_suffix f ".ml"
          && (not (String.equal base own))
          && exists proof_extension
          && not (exists ".mli"))
          (source_path dir f))
  in
  List.concat_map (Stdlib.Filename.dirname file :: include_dirs) ~f:in_dir

(** Whether the implementation [path] declares only module types, so that it is its own
    interface. *)
let module_types_only path =
  try
    let lexbuf = Lexing.from_string (Stdio.In_channel.read_all path) in
    Location.init lexbuf path;
    let items = Parse.implementation lexbuf in
    (not (List.is_empty items))
    && List.for_all items ~f:(fun (item : Parsetree.structure_item) ->
        match item.pstr_desc with Pstr_modtype _ | Pstr_attribute _ -> true | _ -> false)
  with _ -> false

(** The implementations without an interface or proof in [file]'s directory, then in
    [include_dirs], that declare only module types: each is its own interface. *)
let module_type_files ~include_dirs file =
  let own = Stdlib.Filename.(remove_extension (basename file)) in
  let in_dir dir =
    List.filter_map
      (List.sort (Array.to_list (Stdlib.Sys.readdir dir)) ~compare:String.compare)
      ~f:(fun f ->
        let base = Stdlib.Filename.remove_extension f in
        let exists ext =
          Stdlib.Sys.file_exists (Stdlib.Filename.concat dir (base ^ ext))
        in
        let path = source_path dir f in
        Option.some_if
          (Stdlib.Filename.check_suffix f ".ml"
          && (not (String.equal base own))
          && (not (exists ".mli"))
          && (not (exists proof_extension))
          && module_types_only path)
          path)
  in
  List.concat_map (Stdlib.Filename.dirname file :: include_dirs) ~f:in_dir

(** The top-level modules [structure] and its interface [signature] name in module types
    and module paths. *)
let named_modules (structure : Parsetree.structure) (signature : Parsetree.signature) =
  let found = ref [] in
  let rec head : Longident.t -> unit = function
    | Lident name -> found := name :: !found
    | Ldot ({ txt = parent; _ }, _) -> head parent
    | Lapply ({ txt = left; _ }, { txt = right; _ }) ->
        head left;
        head right
  in
  let iterator =
    {
      Ast_iterator.default_iterator with
      module_type =
        (fun self mty ->
          begin match mty.pmty_desc with
          | Pmty_ident { txt; _ } | Pmty_alias { txt; _ } -> head txt
          | _ -> ()
          end;
          Ast_iterator.default_iterator.module_type self mty);
      module_expr =
        (fun self expression ->
          begin match expression.pmod_desc with
          | Pmod_ident { txt; _ } -> head txt
          | _ -> ()
          end;
          Ast_iterator.default_iterator.module_expr self expression);
    }
  in
  iterator.structure iterator structure;
  iterator.signature iterator signature;
  !found

(** The view of the module [name] in [file], if it has spec functors. *)
let load_view ~env ~name file =
  let lexbuf = Lexing.from_string (Stdio.In_channel.read_all file) in
  Location.init lexbuf file;
  Location.input_name := file;
  Lexer.init ();
  let parsed = Includes.rewrite (Parse.implementation lexbuf) in
  let* proof = companion_proof ~read:disk file in
  match proof with
  | None -> Ok None
  | Some ((proof_file, proof_text) as proof) ->
      let* contents = load_proof proof in
      let* interface =
        Module_views.view ~env ~proof_file ~proof_text parsed contents.declarations
      in
      Ok
        (Option.map interface ~f:(fun interface ->
             { Library_functors.name; file = proof_file; interface }))

(** Imported mathematical declarations extend annotation environments only. *)
let library_proof_scopes ~runtime_env env libraries =
  let* env, model_id, model_declaration =
    let name = "Stdlib_model" in
    let* () =
      try
        let _, declaration = Env.find_module_by_name (Lident name) env in
        Error
          (Report.error Type declaration.md_loc
             ("The module " ^ name ^ " is reserved for specifications"))
      with Stdlib.Not_found -> Ok ()
    in
    let declaration =
      Ast_helper.Sig.module_
        (Ast_helper.Md.mk (Location.mknoloc (Some name)) (Ast_helper.Mty.signature []))
    in
    let typed = Typemod.type_interface env [ declaration ] in
    match typed.sig_type with
    | [ Types.Sig_module (id, _, declaration, _, _) ] ->
        Ok (typed.sig_final_env, id, declaration)
    | _ ->
        Error
          (Report.error Type Location.none "Cannot create the library model namespace")
  in
  let* env, scopes, entries, _, libraries =
    List.fold_result libraries ~init:(env, [], [], [], [])
      ~f:(fun (env, scopes, entries, model_members, imported) library ->
        match library.library_proof with
        | None -> Ok (env, scopes, entries, model_members, library :: imported)
        | Some proof ->
            let* () =
              Result.all_unit
                (List.map proof.proof_declarations ~f:(function
                  | S.Proof_function _ | Proof_lemma _ -> Ok ()
                  | declaration ->
                      Report.unsupported (Proof_scopes.name declaration).pid_loc
                        "A declaration other than a function or lemma in a library proof"))
            in
            let library_path = Path.Pident library.library_id in
            let declaration = Env.find_module library_path env in
            let lexical =
              Option.value_map library.library.typed_signature ~default:env
                ~f:(fun signature -> signature.Typedtree.sig_final_env)
            in
            let lexical =
              Env.add_module_declaration ~check:false library.library_id Mp_present
                declaration lexical
              |> add_spec_bindings (specification_bindings runtime_env env)
            in
            let* lexical =
              match Env.open_signature Asttypes.Override library_path lexical with
              | Ok lexical -> Ok lexical
              | Error (`Not_found | `Functor) ->
                  Error
                    (Report.error Type library.library.scope.location
                       "Cannot resolve the library proof's module")
            in
            let* proof_env, _, _, _, _, _ =
              Proof_types.elaborate_proof_types ~add_standard:false lexical None
                proof.proof_declarations
            in
            let bindings = specification_bindings lexical proof_env in
            let member_id = Ident.create_local proof.proof_module in
            let owner = Path.Pdot (Pident model_id, proof.proof_module) in
            let location = Location.in_file proof.proof_file in
            let stop =
              {
                location.loc_end with
                pos_cnum = String.length proof.proof_text;
                pos_lnum = 1 + String.count proof.proof_text ~f:(Char.equal '\n');
                pos_bol =
                  Option.value_map
                    (String.rfindi proof.proof_text ~f:(fun _ c -> Char.equal c '\n'))
                    ~default:0 ~f:(( + ) 1);
              }
            in
            let location = { location with loc_end = stop } in
            let model_members =
              model_members
              @ [
                  Types.Sig_module
                    ( member_id,
                      Mp_present,
                      {
                        model_declaration with
                        md_type = Mty_signature bindings;
                        md_loc = location;
                      },
                      Trec_not,
                      Exported );
                ]
            in
            let env =
              Env.add_module_declaration ~check:false model_id Mp_present
                { model_declaration with md_type = Mty_signature model_members }
                env
            in
            let structure, _, _, _, _ = Typemod.type_structure proof_env [] in
            let scope =
              Proof_scopes.
                {
                  owner = Some owner;
                  declaration_id = Some member_id;
                  namespace = [ library.library_name ];
                  parent = None;
                  environment = proof_env;
                  parameters = [];
                  structure;
                  public_type = None;
                  sealed = false;
                  definition = None;
                  source_location = location;
                  proof_location = Some location;
                }
            in
            let additions =
              List.map proof.proof_declarations ~f:(fun declaration ->
                  let member = Proof_scopes.name declaration in
                  Proof_scopes.
                    {
                      id = Ident.create_local member.pid_str;
                      name = member;
                      declaration;
                      scope;
                    })
            in
            let library =
              {
                library with
                library_proof = Some { proof with proof_owner = Some owner };
              }
            in
            Ok
              ( env,
                scopes @ [ scope ],
                entries @ additions,
                model_members,
                library :: imported ))
  in
  Ok (env, scopes, entries, List.rev libraries)

(** Resolve field modes once across the source and its module proof scopes. *)
let canonical_field_paths (scopes : Proof_scopes.t) =
  let type_paths =
    List.concat_map scopes.scopes ~f:(fun scope ->
        List.concat_map scope.Proof_scopes.structure.str_items ~f:(fun item ->
            match item.Typedtree.str_desc with
            | Tstr_type (_, declarations) ->
                List.map declarations ~f:(fun declaration ->
                    let local = Path.Pident declaration.Typedtree.typ_id in
                    let public =
                      match scope.owner with
                      | None -> local
                      | Some owner -> Path.Pdot (owner, declaration.typ_name.txt)
                    in
                    (local, public))
            | _ -> []))
  in
  let rec canonicalize = function
    | Path.Pextra_ty (parent, extra) -> Path.Pextra_ty (canonicalize parent, extra)
    | path ->
        Proof_scopes.canonical_owner scopes
          (Option.value (List.Assoc.find type_paths path ~equal:Path.same) ~default:path)
  in
  canonicalize

let access_field_declarations ~canonicalize (scopes : Proof_scopes.t) =
  let* fields =
    Result.all
      (List.filter_map scopes.declarations ~f:(fun entry ->
           match entry.Proof_scopes.declaration with
           | Proof_access_field
               { access_name; access_kind; access_owner; access_selector } ->
               Some
                 (Access_fields.resolve ~environment:entry.scope.environment
                    ~name:access_name ~kind:access_kind ~owner:access_owner
                    ~selector:access_selector ~core_type)
           | _ -> None))
  in
  let fields =
    List.map fields ~f:(fun field ->
        { field with Access_fields.record_path = canonicalize field.record_path })
  in
  let* () = Access_fields.validate_registry fields in
  Ok fields

let interface_field_disciplines ?owner (interface : interface) =
  match interface.typed_signature with
  | None -> Ok []
  | Some signature -> Field_disciplines.collect_signature ?owner signature

(** Where a program comes from: files on disk, or a module of the standard library,
    checked as a program of its own: its implementation, empty if it has none, against the
    contracts of the values it defines, with its models and lemmas. *)
type origin = Disk | Standard_module of string

(** The file of the standard library's module [name] with [extension]. *)
let standard_file name extension =
  "caravan/stdlib/" ^ String.uncapitalize name ^ extension

(** The standard library's modules that [--check-stdlib] checks: those with an
    implementation or a proof. *)
let checked_standard_modules =
  List.map Stdlib_sources.implementations ~f:fst @ List.map Stdlib_sources.proofs ~f:fst
  |> List.stable_dedup ~compare:String.compare

(** The standard library's module [name], as files of its own. A module without an
    implementation has an empty one, and no interface to check it against. *)
let standard_read name file =
  let find sources = List.Assoc.find sources name ~equal:String.equal in
  let implementation = find Stdlib_sources.implementations in
  let text extension text =
    if String.equal file (standard_file name extension) then text else None
  in
  List.find_map ~f:Fn.id
    [
      text ".ml" (Some (Option.value implementation ~default:""));
      text ".mli" (Option.bind implementation ~f:(fun _ -> find Stdlib_sources.sources));
      text proof_extension (find Stdlib_sources.proofs);
    ]

(** [interface] without the values that [signature], its implementation's, leaves out, and
    without their annotations, up to the next item: those of a standard-library module
    whose contracts stay trusted. *)
let defined_values signature interface =
  let defined (item : Parsetree.signature_item) =
    match item.psig_desc with
    | Psig_value { pval_name; _ } ->
        List.exists signature ~f:(function
          | Types.Sig_value (id, _, _) -> String.equal (Ident.name id) pval_name.txt
          | _ -> false)
    | _ -> true
  in
  let offset (loc : Location.t) = loc.loc_start.pos_cnum in
  let rec removed_ranges = function
    | [] -> []
    | (item : Parsetree.signature_item) :: rest ->
        let ranges = removed_ranges rest in
        if defined item then ranges
        else
          let next =
            Option.value_map (List.hd rest) ~default:Int.max_value ~f:(fun next ->
                offset next.Parsetree.psig_loc)
          in
          (offset item.psig_loc, next) :: ranges
  in
  let ranges = removed_ranges interface.signature in
  {
    interface with
    signature = List.filter interface.signature ~f:defined;
    interface_comments =
      List.filter interface.interface_comments ~f:(fun (_, loc) ->
          not
            (List.exists ranges ~f:(fun (start, next) ->
                 offset loc >= start && offset loc < next)));
  }

(** [interface] without its values' local attributes: a promise to clients, which a copy
    of the standard library being checked does not need. *)
let without_local interface =
  let value (item : Parsetree.signature_item) =
    match item.psig_desc with
    | Psig_value description ->
        {
          item with
          psig_desc =
            Psig_value
              {
                description with
                pval_attributes =
                  List.filter description.pval_attributes ~f:(fun attribute ->
                      not (String.equal attribute.attr_name.txt "caravan.local"));
              };
        }
    | _ -> item
  in
  { interface with signature = List.map interface.signature ~f:value }

(** Parses and type-checks [file], in the environment of the standard library and the
    libraries in its directory and [include_dirs]. The front end reports errors by
    raising; they are returned here. *)
let load ?(include_dirs = []) ?(discover_dependencies = true) ?(origin = Disk)
    (file : string) : (t, Report.error) Result.t =
  try
    let read =
      match origin with Disk -> disk | Standard_module name -> standard_read name
    in
    let on_disk = match origin with Disk -> true | Standard_module _ -> false in
    let* project =
      if (not on_disk) || not discover_dependencies then Ok Dune_project.empty
      else Dune_project.resolve ~file
    in
    let standard_library =
      let root = Stdlib.Filename.(dirname (dirname Stdlib.Sys.executable_name)) in
      let directory = Stdlib.Filename.concat root "lib/ocaml" in
      Option.some_if
        (Stdlib.Sys.file_exists (Stdlib.Filename.concat root "manifest.json")
        && Stdlib.Sys.file_exists (Stdlib.Filename.concat directory "stdlib.cmi"))
        directory
    in
    Compmisc.init_path ?standard_library ();
    (* Caravan reports what OCaml warns about that matters to it, as a non-exhaustive match. *)
    let (_ : Warnings.alert option) = Warnings.parse_options false "-a" in
    let env = Compmisc.initial_env () in
    let* standard_libraries = standard_interfaces env in
    let libraries =
      List.map
        (if not on_disk then []
         else
           library_files ~include_dirs file @ project.interfaces
           |> List.stable_dedup ~compare:(fun left right ->
               String.compare
                 (Stdlib.Filename.basename left)
                 (Stdlib.Filename.basename right)))
        ~f:(fun file ->
          {
            Library_functors.name =
              String.capitalize Stdlib.Filename.(remove_extension (basename file));
            file;
            interface = load_interface file;
          })
    in
    let* text =
      match read file with
      | Some text -> Ok text
      | None -> Error (Report.error Type (file_start file) ("No such file: " ^ file))
    in
    let lexbuf = Lexing.from_string text in
    Location.init lexbuf file;
    Location.input_name := file;
    Lexer.init ();
    let parsed = Includes.rewrite (Parse.implementation lexbuf) in
    let scope = Declaration_scope.of_lexbuf ~file lexbuf in
    let comments = Lexer.comments () in
    let* views =
      let used = List.map (Library_functors.used parsed) ~f:fst in
      Result.all
        (List.filter_map
           (if on_disk then view_files ~include_dirs file else [])
           ~f:(fun view ->
             let name =
               String.capitalize Stdlib.Filename.(remove_extension (basename view))
             in
             Option.some_if
               (List.mem used name ~equal:String.equal
               && not
                    (List.exists libraries ~f:(fun library ->
                         String.equal library.Library_functors.name name)))
               (load_view ~env ~name view)))
    in
    (* The module-type modules that the program, its interface, its libraries or those
       modules themselves name. *)
    let module_types =
      let interface =
        Option.value_map (sibling ~read file ".mli") ~default:[] ~f:(fun (file, text) ->
            (parse_interface ~file text).signature)
      in
      let candidates =
        List.filter_map
          (if on_disk then module_type_files ~include_dirs file else [])
          ~f:(fun file ->
            let name =
              String.capitalize Stdlib.Filename.(remove_extension (basename file))
            in
            Option.some_if
              (not
                 (List.exists libraries ~f:(fun library ->
                      String.equal library.Library_functors.name name)))
              (name, file))
      in
      let rec close found named =
        let fresh =
          List.filter candidates ~f:(fun (name, _) ->
              List.mem named name ~equal:String.equal
              && not
                   (List.exists found ~f:(fun library ->
                        String.equal library.Library_functors.name name)))
        in
        if List.is_empty fresh then List.rev found
        else
          let loaded =
            List.map fresh ~f:(fun (name, file) ->
                { Library_functors.name; file; interface = load_interface file })
          in
          close
            (List.rev_append loaded found)
            (List.concat_map loaded ~f:(fun library ->
                 named_modules [] library.interface.signature))
      in
      close []
        (named_modules parsed interface
        @ List.concat_map libraries ~f:(fun library ->
            named_modules [] library.Library_functors.interface.signature))
    in
    Location.input_name := file;
    let libraries = libraries @ module_types @ List.filter_opt views in
    let* libraries, parsed, functor_proofs, functor_comments, functor_inputs =
      Library_functors.synthesize libraries parsed
    in
    let own_comments = comments in
    let comments = comments @ functor_comments in
    let* libraries =
      Interface_dependencies.order
        (List.map libraries ~f:(fun library ->
             (library.Library_functors.name, library.interface)))
        ~name:fst
        ~signature:(fun (_, interface) -> interface.signature)
        ~at:(fun (_, interface) -> interface.scope.location)
    in
    let env, libraries =
      List.fold libraries ~init:(env, [])
        ~f:(fun (env, libraries) (library_name, library) ->
          let library = Closure_specs.library_members ~env ~own:library_name library in
          let declaration =
            Ast_helper.Sig.module_
              (Ast_helper.Md.mk
                 (Location.mknoloc (Some library_name))
                 (Ast_helper.Mty.signature library.signature))
          in
          let typed = Typemod.type_interface env [ declaration ] in
          let library_id, typed_signature =
            match typed.sig_items with
            | [
             {
               sig_desc =
                 Tsig_module
                   { md_id = Some id; md_type = { mty_desc = Tmty_signature s; _ }; _ };
               _;
             };
            ] ->
                (id, Some s)
            | _ -> (Ident.create_local library_name, None)
          in
          let library = { library with typed_signature } in
          ( typed.sig_final_env,
            { library_name; library_id; library; library_proof = None } :: libraries ))
    in
    (* Module types' closure specifications become members applying closures. *)
    let* parsed, member_comments =
      Closure_specs.program_members ~env ~comments:own_comments parsed
    in
    let* parsed, module_comments, module_specifications, module_invariants =
      Closure_specs.module_members ~comments:own_comments parsed
    in
    let member_comments = member_comments @ module_comments in
    let own_comments = own_comments @ member_comments
    and comments = comments @ member_comments in
    let libraries = standard_libraries @ List.rev libraries in
    Env.set_current_unit
      (Unit_info.make ~check_modname:false ~source_file:file Impl
         (Stdlib.Filename.remove_extension file));
    let* proof_file = companion_proof ~read file in
    let* proof_file_contents =
      Option.value_map proof_file
        ~default:(Ok { S.declarations = []; outlines = []; closures = [] })
        ~f:load_proof
    in
    let proof_text = Option.value_map proof_file ~default:"" ~f:snd in
    let proof_file_contents =
      Closure_specs.with_invariants module_invariants proof_file_contents
    in
    let spec_contracts =
      Spec_functors.spec_contracts parsed proof_file_contents.declarations
    in
    let* parsed, declarations =
      Spec_functors.synthesize ~env ~proof_text parsed proof_file_contents.declarations
    in
    let proof_file_contents =
      { proof_file_contents with declarations = functor_proofs @ declarations }
    in
    let* parsed, proof_file_contents, spawn_contracts, spawn_choices =
      Spawn_lifting.lift_all ~env ~text ~proof_text ~comments parsed proof_file_contents
    in
    let* imported =
      List.concat_map libraries ~f:(fun library ->
          let owner = Closure_specs.library_owner library.library_id in
          List.filter_map (Annotation.of_comments library.library.interface_comments)
            ~f:(fun annotation ->
              Option.some_if
                (Poly.equal (Annotation.kind annotation) Closure)
                (Result.map (Annotation.closure annotation) ~f:(fun spec -> (owner, spec)))))
      |> Result.all
    in
    let imported = imported @ module_specifications in
    let* parsed, proof_file_contents, closure_contracts =
      Closure_specs.desugar ~imported ~text parsed proof_file_contents
    in
    let spawn_contracts = spawn_contracts @ closure_contracts in
    (* The functions applying closures follow the program, in its scope. *)
    let scope =
      List.fold closure_contracts ~init:scope ~f:(fun scope (a : Annotation.t) ->
          if a.loc.loc_end.pos_cnum > scope.location.loc_end.pos_cnum then
            {
              Declaration_scope.location = { scope.location with loc_end = a.loc.loc_end };
            }
          else scope)
    in
    let comments =
      List.filter comments ~f:(fun (_, at) ->
          not (List.exists spawn_choices ~f:(Declaration_scope.same_place at)))
    in
    let interface_env = env in
    let typed, signature, _, _, env = Typemod.type_structure env parsed in
    let runtime_env = env in
    let interface =
      Option.map (sibling ~read file ".mli") ~f:(fun (file, text) ->
          let interface = parse_interface ~file text in
          match origin with
          | Standard_module _ -> without_local (defined_values signature interface)
          | Disk -> interface)
    in
    let* interface =
      match interface with
      | None -> Ok None
      | Some interface ->
          Result.map (check_interface interface_env signature interface) ~f:Option.some
    in
    (* Specifications have sequences and pending calls, which OCaml does not. *)
    let _, _, _, _, env =
      Typemod.type_structure env
        (Parse.implementation (Lexing.from_string "type 'a sequence type 'k pending"))
    in
    let sequence, _ = Env.find_type_by_name (Lident "sequence") env in
    let pending, _ = Env.find_type_by_name (Lident "pending") env in
    let env, logical_types =
      List.fold
        [
          ("finset", Datatypes.FinSet, "type 'a finset");
          ("set", Datatypes.Set, "type 'a set");
          ("map", Datatypes.Map, "type ('k, 'v) map");
        ]
        ~init:(env, [])
        ~f:(fun (env, types) (name, kind, declaration) ->
          match find_type_by_name env name with
          | Some _ -> (env, types)
          | None ->
              let _, _, _, _, env =
                Typemod.type_structure env
                  (Parse.implementation (Lexing.from_string declaration))
              in
              let types =
                match find_type_by_name env name with
                | Some (Pident id, _) -> Datatypes.collection id kind :: types
                | _ -> types
              in
              (env, types))
    in
    let env, logical_types =
      match find_type_by_name env "integer" with
      | Some _ -> (env, logical_types)
      | None ->
          let _, _, _, _, env =
            Typemod.type_structure env
              (Parse.implementation (Lexing.from_string "type integer = int"))
          in
          let logical_types =
            match find_type_by_name env "integer" with
            | Some (Pident id, _) -> Datatypes.logical_integer id :: logical_types
            | _ -> logical_types
          in
          (env, logical_types)
    in
    let logical_types = List.rev logical_types in
    specialize_to_interface env typed interface;
    let signature_comments =
      comments
      @ Option.value_map interface ~default:[] ~f:(fun interface ->
          interface.interface_comments)
      @ List.concat_map libraries ~f:(fun library -> library.library.interface_comments)
    in
    Result.bind (Ok proof_file_contents)
      ~f:(fun ({ S.declarations = proof; _ } as proof_file_contents) ->
        let* outline_annotations =
          match proof_file with
          | None -> Ok []
          | Some proof_file ->
              Outline.annotations ~proof_text:(snd proof_file) ~structure:parsed
                ~annotations:(Annotation.of_comments comments)
                proof_file_contents
        in
        let outline_annotations =
          outline_annotations
          @ Spec_functors.signature_annotations ~proof_text proof
          @ spawn_contracts
        in
        let* () =
          Spec_functors.check_typed_parameters ~contracts:spec_contracts
            (Annotation.of_comments own_comments @ outline_annotations)
        in
        let* env, _, _, _, _, _ = Proof_types.elaborate_proof_types env interface [] in
        let* signature_resources =
          Proof_types.signature_ghost_resources env signature_comments
        in
        let* env, imported_resources =
          Proof_types.imported_proof_resources env libraries
        in
        let* env, imported_scopes, imported_entries, libraries =
          library_proof_scopes ~runtime_env env libraries
        in
        let prepare_definition (root_env, resources) parent module_name module_interface
            constraints =
          let family_parameters =
            List.concat_map constraints ~f:(fun (parameters, _, _) -> parameters)
          in
          let declaration =
            S.Proof_resource
              {
                resource_name = module_name;
                resource_functor = module_interface;
                resource_arguments = [];
              }
          in
          let environment =
            add_spec_bindings ~source_modules:(source_module_ids typed)
              (specification_bindings runtime_env root_env)
              parent.Proof_scopes.environment
          in
          let constraint_environment = environment in
          let* local_env, _, all_resources, _, _, _ =
            Proof_types.elaborate_proof_types ~add_standard:false ~allow_interfaces:true
              ~family_parameters ~previous:([], resources, [], [], []) environment None
              [ declaration ]
          in
          let* signatures = Proof_library.signatures module_name.pid_loc in
          let* selected =
            match
              Proof_library.find signatures
                (Proof_library.path_of_qualid module_interface)
            with
            | Some selected when selected.interface -> Ok selected
            | Some _ ->
                Error
                  (Report.error Type
                     (S.qualid_loc module_interface)
                     "A proof-defined module must name an interface")
            | None ->
                Error
                  (Report.error Type
                     (S.qualid_loc module_interface)
                     "Unknown Raven library interface")
          in
          let* () =
            if
              Proof_library.is_resource_algebra signatures selected
              || Proof_library.is_protected_resource signatures selected
            then Ok ()
            else
              Error
                (Report.error Type
                   (S.qualid_loc module_interface)
                   "A proof-defined module must implement ResourceAlgebra or \
                    Ghost.MutexResource")
          in
          let* new_resource =
            match
              List.filter all_resources ~f:(fun resource ->
                  not
                    (List.exists resources ~f:(fun known ->
                         Ident.same known.resource_id resource.resource_id)))
            with
            | [ resource ] -> Ok resource
            | _ ->
                Error
                  (Report.error Type module_name.pid_loc
                     "A proof-defined module could not be registered")
          in
          let* local_env, new_resource =
            List.fold_result constraints ~init:(local_env, new_resource)
              ~f:(fun (environment, resource) (parameters, (name : S.id), typ) ->
                let* () =
                  if String.equal name.pid_str "t" then Ok ()
                  else
                    Error
                      (Report.error Type name.pid_loc
                         "A proof-defined module supports a constraint on type t only")
                in
                let manifest =
                  if List.is_empty parameters then
                    (Typetexp.transl_simple_type constraint_environment ~closed:true
                       (core_type ~at:name.pid_loc typ))
                      .ctyp_type
                  else
                    let parameters, manifest =
                      Proof_types.checked_constructor constraint_environment
                        ~at:name.pid_loc ~name:name.pid_str parameters typ
                    in
                    Option.value_exn
                      (Datatypes.instantiate_alias parameters resource.resource_parameters
                         manifest)
                in
                let carrier_manifest parameters =
                  Option.value_exn
                    (Datatypes.instantiate_alias resource.resource_parameters parameters
                       manifest)
                in
                let* carrier =
                  match
                    List.find resource.resource_type_members ~f:(fun (member, _, _) ->
                        String.equal member "T")
                  with
                  | Some (_, id, declaration)
                    when List.length declaration.type_params = List.length parameters ->
                      Ok
                        ( id,
                          {
                            declaration with
                            type_manifest =
                              Some (carrier_manifest declaration.type_params);
                          } )
                  | Some _ ->
                      Error
                        (Report.error Type name.pid_loc
                           "A proof-defined module does not support a parameterized type \
                            constraint")
                  | None ->
                      Error
                        (Report.error Type name.pid_loc
                           "The proof-defined module interface has no abstract type t")
                in
                let carrier_id, carrier_declaration = carrier in
                let environment =
                  Env.add_type ~check:false carrier_id carrier_declaration environment
                in
                let declaration =
                  Env.find_module (Path.Pident resource.resource_id) environment
                in
                let* signature =
                  match Mtype.scrape environment declaration.md_type with
                  | Mty_signature signature -> Ok signature
                  | Mty_ident _ | Mty_functor _ | Mty_alias _ ->
                      Error
                        (Report.error Type name.pid_loc
                           "A constrained proof-defined module must have a signature")
                in
                let carriers =
                  Path.Pident carrier_id
                  :: Path.Pdot (Path.Pident resource.resource_id, "t")
                  :: List.filter_map signature ~f:(function
                    | Types.Sig_type (id, _, _, _) when String.equal (Ident.name id) "t"
                      ->
                        Some (Path.Pident id)
                    | _ -> None)
                in
                let rec refine typ =
                  match Types.get_desc typ with
                  | Tconstr (path, arguments, _)
                    when List.mem carriers path ~equal:Path.same ->
                      carrier_manifest arguments
                  | Tvar _ | Tunivar _ -> typ
                  | description ->
                      Btype.newgenty (Compiler_types.map_desc refine description)
                in
                let signature =
                  List.map signature ~f:(function
                    | Types.Sig_type (id, declaration, recursive, visibility)
                      when String.equal (Ident.name id) "t" ->
                        Types.Sig_type
                          ( id,
                            {
                              declaration with
                              type_manifest =
                                Some (carrier_manifest declaration.type_params);
                            },
                            recursive,
                            visibility )
                    | Sig_value (id, declaration, visibility) ->
                        Sig_value
                          ( id,
                            { declaration with val_type = refine declaration.val_type },
                            visibility )
                    | item -> item)
                in
                let environment =
                  Env.add_module_declaration ~check:false resource.resource_id Mp_present
                    { declaration with md_type = Mty_signature signature }
                    environment
                in
                let resource =
                  {
                    resource with
                    resource_type_members =
                      List.map resource.resource_type_members
                        ~f:(fun (member, id, declaration) ->
                          ( member,
                            id,
                            if Ident.same id carrier_id then carrier_declaration
                            else declaration ));
                    resource_descriptor =
                      { resource.resource_descriptor with alias = Some manifest };
                    resource_operations =
                      List.map resource.resource_operations
                        ~f:(fun (operation, kind, inputs, output) ->
                          let related =
                            Compiler_types.map_group (output :: inputs) ~f:refine
                          in
                          (operation, kind, List.tl_exn related, List.hd_exn related));
                  }
                in
                Ok (environment, resource))
          in
          let path =
            Option.value_map parent.owner ~default:(Path.Pident new_resource.resource_id)
              ~f:(fun owner -> Path.Pdot (owner, module_name.pid_str))
          in
          let resource =
            Generic_assets.decorate_resource
              {
                new_resource with
                resource_scope = parent.owner;
                resource_path = path;
                resource_environment = local_env;
                resource_definition = true;
              }
          in
          let root_env = if Option.is_none parent.owner then local_env else root_env in
          Ok
            ((root_env, resources @ [ resource ]), { parent with environment = local_env })
        in
        let* (env, definitions), proof_scopes =
          Proof_scopes.resolve_prepared ~location:scope.location ~environment:env
            ~state:(env, imported_resources) ~prepare_definition typed proof
        in
        let proof_scopes =
          {
            proof_scopes with
            scopes = imported_scopes @ proof_scopes.scopes;
            declarations = imported_entries @ proof_scopes.declarations;
          }
        in
        let applications = Functor_context.collect proof_scopes in
        let merge_resources existing additions =
          List.fold additions ~init:existing ~f:(fun existing added ->
              if
                List.exists existing ~f:(fun resource ->
                    Ident.same resource.resource_id added.resource_id)
              then
                List.map existing ~f:(fun resource ->
                    if Ident.same resource.resource_id added.resource_id then added
                    else resource)
              else existing @ [ added ])
        in
        let initial = (env, [], [], definitions, [], [], [], proof_scopes) in
        Result.bind
          (List.fold_result proof ~init:initial
             ~f:(fun
                 ( env,
                   root_types,
                   scoped_types,
                   resources,
                   fields,
                   aus,
                   tasks,
                   proof_scopes )
                 declaration
               ->
               match declaration with
               | S.Proof_module { module_name; _ } ->
                   let* ( env,
                          proof_scopes,
                          types,
                          module_resources,
                          module_fields,
                          module_aus,
                          module_tasks ) =
                     Proof_types.scoped_proof_types ~applications
                       ~only:[ module_name.pid_str ] ?public_interface:interface
                       ~comments:signature_comments ~previous_resources:resources
                       runtime_env env proof_scopes
                   in
                   Ok
                     ( env,
                       root_types,
                       scoped_types @ types,
                       merge_resources resources module_resources,
                       fields @ module_fields,
                       aus @ module_aus,
                       tasks @ module_tasks,
                       proof_scopes )
               | S.Proof_definition { module_name; _ } ->
                   let* ( env,
                          proof_scopes,
                          types,
                          module_resources,
                          module_fields,
                          module_aus,
                          module_tasks ) =
                     Proof_types.scoped_proof_types ~applications
                       ~only:[ module_name.pid_str ] ?public_interface:interface
                       ~comments:signature_comments ~previous_resources:resources
                       runtime_env env proof_scopes
                   in
                   Ok
                     ( env,
                       root_types,
                       scoped_types @ types,
                       merge_resources resources module_resources,
                       fields @ module_fields,
                       aus @ module_aus,
                       tasks @ module_tasks,
                       proof_scopes )
               | declaration ->
                   let* env, root_types, resources, fields, aus, tasks =
                     Proof_types.elaborate_proof_types ~add_standard:false
                       ~previous:(root_types, resources, fields, aus, tasks)
                       ~complete_proof:proof env interface [ declaration ]
                   in
                   Ok
                     ( env,
                       root_types,
                       scoped_types,
                       resources,
                       fields,
                       aus,
                       tasks,
                       proof_scopes )))
          ~f:(fun
              ( env,
                root_types,
                scoped_types,
                proof_resources,
                proof_fields,
                proof_aus,
                proof_tasks,
                proof_scopes )
            ->
            let* proof_scopes, implicit =
              Proof_types.implicit_ghost_scopes ~comments:signature_comments proof_scopes
            in
            let* ( env,
                   proof_scopes,
                   implicit_types,
                   implicit_resources,
                   implicit_fields,
                   implicit_aus,
                   implicit_tasks ) =
              match implicit with
              | [] -> Ok (env, proof_scopes, [], [], [], [], [])
              | _ ->
                  Proof_types.scoped_proof_types ~applications
                    ~only_ids:
                      (List.filter_map implicit ~f:(fun scope ->
                           scope.Proof_scopes.declaration_id))
                    ?public_interface:interface ~comments:signature_comments
                    ~previous_resources:proof_resources runtime_env env proof_scopes
            in
            let proof_scopes =
              Proof_scopes.map_environments proof_scopes ~f:(fun scope ->
                  if Option.is_none scope.owner then env else scope.environment)
            in
            let proof_types = root_types @ scoped_types @ implicit_types in
            let proof_applications =
              applications
              @ List.filter (Functor_context.collect proof_scopes)
                  ~f:(fun (application : Functor_context.application) ->
                    Option.is_none
                      (Functor_context.find_at applications application.location))
            in
            let* proof_resources =
              Result.all
                (List.map (proof_resources @ implicit_resources) ~f:(fun resource ->
                     if
                       (not resource.resource_definition)
                       || Option.is_some resource.resource_application
                     then Ok resource
                     else
                       let at = resource.resource_at in
                       let* definition =
                         match
                           List.find proof_scopes.scopes ~f:(fun scope ->
                               Option.exists scope.owner
                                 ~f:(Path.same resource.resource_path)
                               && Option.exists scope.declaration_id
                                    ~f:(Ident.same resource.resource_id))
                         with
                         | Some scope -> Ok scope
                         | None ->
                             Error
                               (Report.error Type at
                                  "A proof-defined resource has no owning scope")
                       in
                       let* type_id =
                         try
                           match
                             Env.find_type_by_name (Lident "t") definition.environment
                           with
                           | Pident id, _ -> Ok id
                           | _ ->
                               Error
                                 (Report.error Type at
                                    "A proof-defined resource algebra must declare type t")
                         with Stdlib.Not_found ->
                           Error
                             (Report.error Type at
                                "A proof-defined resource algebra must declare type t")
                       in
                       let* () =
                         if
                           List.exists proof_types ~f:(fun data ->
                               Option.exists data.Datatypes.id ~f:(Ident.same type_id))
                         then Ok ()
                         else
                           Error
                             (Report.error Type at
                                "A proof-defined resource algebra must declare type t")
                       in
                       Ok
                         {
                           resource with
                           resource_representation =
                             Some
                               (Ctype.newconstr (Path.Pident type_id)
                                  resource.resource_parameters);
                         }))
            in
            let canonicalize = canonical_field_paths proof_scopes in
            let* field_disciplines =
              Field_disciplines.collect_structure ~canonicalize typed
            in
            let* public_fields =
              match interface with
              | None -> Ok []
              | Some interface -> interface_field_disciplines interface
            in
            let* library_fields =
              Result.all
                (List.map libraries ~f:(fun library ->
                     interface_field_disciplines ~owner:(Path.Pident library.library_id)
                       library.library))
            in
            let signature_field_disciplines =
              public_fields @ List.concat library_fields
            in
            let* proof_access_fields =
              access_field_declarations ~canonicalize proof_scopes
            in
            Ok
              {
                file;
                text;
                scope;
                typed;
                comments;
                outline_annotations;
                env;
                sequence;
                logical_types;
                proof_types =
                  List.sort proof_types ~compare:(fun a b ->
                      Int.compare a.Datatypes.at.loc_start.pos_cnum
                        b.Datatypes.at.loc_start.pos_cnum);
                proof_resources;
                signature_resources;
                proof_fields = proof_fields @ implicit_fields;
                field_disciplines;
                signature_field_disciplines;
                proof_access_fields;
                proof_aus = proof_aus @ implicit_aus;
                proof_tasks = proof_tasks @ implicit_tasks;
                proof_applications;
                pending;
                interface;
                proof;
                closure_specs = proof_file_contents.closures;
                library_closure_specs = imported;
                proof_scopes;
                libraries;
                project_dependencies = project.dependencies;
                proof_file = Option.map proof_file ~f:fst;
                separate_inputs =
                  Option.to_list (Option.map proof_file ~f:fst) @ functor_inputs;
                spec_bindings = specification_bindings runtime_env env;
              }))
  with exn -> (
    match Report.of_exn exn with
    | Some error -> Error (Closure_specs.explained error)
    | None ->
        Error (Report.error Type (Location.in_file file) (Stdlib.Printexc.to_string exn)))

(** The OCaml type that the type [t] of an annotation at [at] denotes in [env]. The
    compiler's type checker reports errors by raising. *)
let ocaml_type ?(variables = []) ?(closed = true) (env : Env.t) ~(at : Location.t)
    (t : S.pty) : (Types.type_expr, Report.error) Result.t =
  try
    let env, aliases =
      List.fold variables ~init:(env, []) ~f:(fun (env, aliases) (name, variable) ->
          let id =
            Ident.create_local (Compiler_types.internal_name ~at ("proof_type_" ^ name))
          in
          let declaration = Ctype.new_local_type ~loc:at Definition in
          (Env.add_type ~check:false id declaration env, (name, id, variable) :: aliases))
    in
    let mapper =
      {
        Ast_mapper.default_mapper with
        typ =
          (fun self typ ->
            match typ.Parsetree.ptyp_desc with
            | Ptyp_var name ->
                begin match
                  List.find aliases ~f:(fun (bound, _, _) -> String.equal bound name)
                with
                | Some (_, id, _) ->
                    {
                      typ with
                      ptyp_desc =
                        Ptyp_constr
                          ({ txt = Lident (Ident.name id); loc = typ.ptyp_loc }, []);
                    }
                | None -> typ
                end
            | _ -> Ast_mapper.default_mapper.typ self typ);
      }
    in
    let typed =
      Typetexp.TyVarEnv.with_local_scope (fun () ->
          if not closed then Typetexp.TyVarEnv.reset ();
          Typetexp.transl_simple_type env ~closed (mapper.typ mapper (core_type ~at t)))
    in
    let rec restore typ =
      match Types.get_desc typ with
      | Tconstr (Pident id, [], _) ->
          Option.value_map
            (List.find aliases ~f:(fun (_, alias, _) -> Ident.same alias id))
            ~default:typ
            ~f:(fun (_, _, variable) -> variable)
      | Tvar _ | Tunivar _ -> typ
      | desc -> Ctype.newty (Compiler_types.map_desc restore desc)
    in
    Ok (if List.is_empty aliases then typed.ctyp_type else restore typed.ctyp_type)
  with exn -> (
    match Report.of_exn exn with
    | Some error -> Error error
    | None -> Error (Report.error Type at (Stdlib.Printexc.to_string exn)))

(** One scheme preserves the sharing of type variables across declaration parameters. *)
let ocaml_types env ~at types =
  match types with
  | [] -> Ok []
  | _ -> (
      try
        let core =
          match types with
          | [ typ ] -> core_type ~at typ
          | _ ->
              Ast_helper.Typ.tuple ~loc:at
                (List.map types ~f:(fun typ -> (None, core_type ~at typ)))
        in
        let typed =
          Typetexp.TyVarEnv.with_local_scope (fun () ->
              Typetexp.transl_type_scheme env core)
        in
        begin match types with
        | [ _ ] -> Ok [ typed.ctyp_type ]
        | _ ->
            begin match Types.get_desc typed.ctyp_type with
            | Ttuple components -> Ok (List.map components ~f:snd)
            | _ ->
                Error
                  (Report.error Type at "Expected a tuple of declaration parameter types")
            end
        end
      with exn ->
        begin match Report.of_exn exn with
        | Some error -> Error error
        | None -> Error (Report.error Type at (Stdlib.Printexc.to_string exn))
        end)

(** The opaque OCaml reference type of proof-only storage. *)
let ghost_type env ~at =
  ocaml_type env ~at
    (S.PTtyapp (Qdot (Qid (S.mk_id ~loc:at "Ghost"), S.mk_id ~loc:at "t"), []))

(** Compiler-only operations used to type-check logical expressions. *)
let logical_check_signature =
  "module Caravan__logical_check : sig\n\
   val quantify : ('a -> bool) -> bool\n\
   val implies : bool -> bool -> bool\n\
   val equal : 'a -> 'a -> bool\n\
   val not_equal : 'a -> 'a -> bool\n\
   val to_sequence : 'a list -> 'a sequence\n\
   val sequence_index : 'a sequence -> integer -> 'a\n\
   val sequence_length : 'a sequence -> integer\n\
   val sequence_last : 'a sequence -> 'a\n\
   val sequence_drop : integer -> 'a sequence -> 'a sequence\n\
   val sequence_take : integer -> 'a sequence -> 'a sequence\n\
   val sequence_append : 'a sequence -> 'a sequence -> 'a sequence\n\
   module Set : sig\n\
   val empty : 'a set\n\
   val singleton : 'a -> 'a set\n\
   val mem : 'a -> 'a set -> bool\n\
   val union : 'a set -> 'a set -> 'a set\n\
   val inter : 'a set -> 'a set -> 'a set\n\
   val diff : 'a set -> 'a set -> 'a set\n\
   val subset : 'a set -> 'a set -> bool\n\
   val of_predicate : ('a -> bool) -> 'a set\n\
   end\n\
   module Finset : sig\n\
   val empty : 'a finset\n\
   val singleton : 'a -> 'a finset\n\
   val mem : 'a -> 'a finset -> bool\n\
   val union : 'a finset -> 'a finset -> 'a finset\n\
   val inter : 'a finset -> 'a finset -> 'a finset\n\
   val diff : 'a finset -> 'a finset -> 'a finset\n\
   val subset : 'a finset -> 'a finset -> bool\n\
   val choose : 'a finset -> 'a\n\
   end\n\
   module Map : sig\n\
   val const : 'v -> ('k,'v) map\n\
   val get : ('k,'v) map -> 'k -> 'v\n\
   val set : ('k,'v) map -> 'k -> 'v -> ('k,'v) map\n\
   end\n\
   end"

let logical_constant ~loc = function
  | S.Pconst_integer (text, suffix) -> Ast_helper.Const.integer ~loc ?suffix text
  | Pconst_char c -> Ast_helper.Const.char ~loc c
  | Pconst_string (text, _) -> Ast_helper.Const.string ~loc text
  | Pconst_float text -> Ast_helper.Const.float ~loc text

let rec logical_pattern (p : S.pat) =
  let loc = p.pat_loc in
  match p.pat_desc with
  | Pwild -> Ast_helper.Pat.any ~loc ()
  | Pid name -> Ast_helper.Pat.var ~loc { txt = name.pid_str; loc }
  | Ptuple pats ->
      Ast_helper.Pat.tuple ~loc
        (List.map pats ~f:(fun p -> (None, logical_pattern p)))
        Closed
  | Pcast (p, typ) ->
      Ast_helper.Pat.constraint_ ~loc (logical_pattern p) (core_type ~at:loc typ)
  | Pconstr (q, arg) ->
      Ast_helper.Pat.construct ~loc
        { txt = longident q; loc }
        (Option.map arg ~f:(fun p -> ([], logical_pattern p)))
  | Pconst c -> Ast_helper.Pat.constant ~loc (logical_constant ~loc c)

let logical_lambda ~loc (id : S.id) typ body =
  let pattern =
    Ast_helper.Pat.var ~loc:id.pid_loc { txt = id.pid_str; loc = id.pid_loc }
  in
  let pattern =
    Option.value_map typ ~default:pattern ~f:(fun typ ->
        Ast_helper.Pat.constraint_ ~loc pattern (core_type ~at:loc typ))
  in
  Ast_helper.Exp.function_ ~loc
    [ { Parsetree.pparam_loc = loc; pparam_desc = Pparam_val (Nolabel, None, pattern) } ]
    None (Pfunction_body body)

let logical_helper ~loc path =
  let path =
    List.fold path ~init:(Longident.Lident "Caravan__logical_check")
      ~f:(fun parent name -> Longident.Ldot ({ txt = parent; loc }, { txt = name; loc }))
  in
  Ast_helper.Exp.ident ~loc { txt = path; loc }

let logical_builtin_path ~functions = function
  | S.Qdot (Qid m, op)
    when List.mem [ "Set"; "Finset"; "Map" ] m.pid_str ~equal:String.equal
         && not (List.mem functions (m.pid_str ^ "." ^ op.pid_str) ~equal:String.equal) ->
      Some [ m.pid_str; op.pid_str ]
  | Qid { pid_str = "to_sequence"; _ }
    when not (List.mem functions "to_sequence" ~equal:String.equal) ->
      Some [ "to_sequence" ]
  | Qid { pid_str = "++"; _ } when not (List.mem functions "++" ~equal:String.equal) ->
      Some [ "sequence_append" ]
  | Qid { pid_str = "([])"; _ } -> Some [ "sequence_index" ]
  | Qid { pid_str = ("length" | "last" | "drop" | "take") as operation; _ }
    when not (List.mem functions operation ~equal:String.equal) ->
      Some [ "sequence_" ^ operation ]
  | Qid { pid_str = "==="; _ } -> Some [ "equal" ]
  | Qid { pid_str = "=/="; _ } -> Some [ "not_equal" ]
  | Qid { pid_str = "->" | "<->"; _ } -> Some [ "implies" ]
  | _ -> None

let logical_identifier ~functions ~loc q =
  match logical_builtin_path ~functions q with
  | Some path -> logical_helper ~loc path
  | None -> (
      match q with
      | Qid { pid_str = "/\\"; _ } -> Ast_helper.Exp.ident ~loc { txt = Lident "&&"; loc }
      | Qid { pid_str = "\\/"; _ } -> Ast_helper.Exp.ident ~loc { txt = Lident "||"; loc }
      | Qid { pid_str = "-"; pid_fixity = Prefix; _ } ->
          Ast_helper.Exp.ident ~loc { txt = Lident "~-"; loc }
      | _ -> Ast_helper.Exp.ident ~loc { txt = longident q; loc })

let logical_constructor q =
  let last = match q with S.Qid id | Qdot (_, id) -> id.pid_str in
  String.equal last "[]" || String.equal last "::" || String.equal last "()"
  || match String.get last 0 with 'A' .. 'Z' -> true | _ -> false

let rec logical_pattern_names (pattern : S.pat) =
  match pattern.pat_desc with
  | Pid id -> [ id.pid_str ]
  | Ptuple patterns -> List.concat_map patterns ~f:logical_pattern_names
  | Pcast (pattern, _) -> logical_pattern_names pattern
  | Pconstr (_, Some pattern) -> logical_pattern_names pattern
  | Pwild | Pconst _ | Pconstr (_, None) -> []

let shadow_list_projection is_list names =
  let rec shadowed (term : S.term) =
    match term.term_desc with
    | Tvar (Qid id) -> List.mem names id.pid_str ~equal:String.equal
    | Tfield (base, _) -> shadowed base
    | _ -> false
  in
  fun term -> (not (shadowed term)) && is_list term

(** The name under which the type of the field [field] of the record [record], one that no
    OCaml type declares, is known to logical expressions. *)
let record_field record field = record ^ "." ^ field

(** Drops synthetic projections when a lexical binding shadows their record. *)
let shadow_record_projections names variables =
  List.filter variables ~f:(fun (variable, _) ->
      not
        (List.exists names ~f:(fun name -> String.is_prefix variable ~prefix:(name ^ "."))))

let shadow_logical_functions names functions =
  names
  @ List.filter functions ~f:(fun function_ ->
      not
        (List.exists names ~f:(fun name ->
             String.is_prefix function_ ~prefix:(name ^ "."))))

let rec logical_list_literal (term : S.term) =
  match term.term_desc with
  | Tvar (Qid { pid_str = "[]"; _ }) -> true
  | Tapply
      ( { term_desc = Tapply ({ term_desc = Tvar (Qid { pid_str = "::"; _ }); _ }, _); _ },
        tail ) ->
      logical_list_literal tail
  | _ -> false

let rec logical_expression ~functions ~is_list (term : S.term) =
  let loc = term.term_loc in
  let exp = logical_expression ~functions ~is_list in
  let apply callee args =
    Ast_helper.Exp.apply ~loc callee
      (List.map args ~f:(fun arg -> (Asttypes.Nolabel, arg)))
  in
  match term.term_desc with
  | Ttrue | Tfalse ->
      Ok
        (Ast_helper.Exp.construct ~loc
           {
             txt = Lident (match term.term_desc with Ttrue -> "true" | _ -> "false");
             loc;
           }
           None)
  | Tconst c -> Ok (Ast_helper.Exp.constant ~loc (logical_constant ~loc c))
  | Tvar q when logical_constructor q ->
      Ok (Ast_helper.Exp.construct ~loc { txt = longident q; loc } None)
  | Tvar q -> Ok (logical_identifier ~functions ~loc q)
  | Tfield ({ term_desc = Tvar (Qid record); _ }, Qid field)
    when List.mem functions
           (record_field record.pid_str field.pid_str)
           ~equal:String.equal ->
      Ok
        (Ast_helper.Exp.ident ~loc
           { txt = Lident (record_field record.pid_str field.pid_str); loc })
  | Tapply
      ( {
          term_desc =
            Tapply
              ({ term_desc = Tvar (Qid ({ pid_str = "++"; _ } as operator)); _ }, left);
          _;
        },
        right )
    when Option.is_some (logical_builtin_path ~functions (Qid operator)) ->
      let operand term =
        let* value = exp term in
        Ok
          (if logical_list_literal term then
             apply (logical_helper ~loc:term.term_loc [ "to_sequence" ]) [ value ]
           else value)
      in
      let* left = operand left in
      let* right = operand right in
      Ok (apply (logical_helper ~loc [ "sequence_append" ]) [ left; right ])
  | Tapply
      ( {
          term_desc = Tapply ({ term_desc = Tvar (Qid { pid_str = "::"; _ }); _ }, head);
          _;
        },
        tail ) ->
      let* head = exp head in
      let* tail = exp tail in
      Ok
        (Ast_helper.Exp.construct ~loc { txt = Lident "::"; loc }
           (Some (Ast_helper.Exp.tuple ~loc [ (None, head); (None, tail) ])))
  | Tapply ({ term_desc = Tvar q; _ }, arg) when logical_constructor q ->
      let* arg = exp arg in
      Ok (Ast_helper.Exp.construct ~loc { txt = longident q; loc } (Some arg))
  | Tapply (callee, arg) ->
      let* callee = exp callee in
      let* arg = exp arg in
      Ok (apply callee [ arg ])
  | Tinfix _ -> exp (S.chain term)
  | Tif (condition, yes, no) ->
      let* condition = exp condition in
      let* yes = exp yes in
      let* no = exp no in
      Ok (Ast_helper.Exp.ifthenelse ~loc condition yes (Some no))
  | Tlet (pattern, rhs, body) ->
      let* rhs = exp rhs in
      let is_list = shadow_list_projection is_list (logical_pattern_names pattern) in
      let functions =
        shadow_logical_functions (logical_pattern_names pattern) functions
      in
      let* body = logical_expression ~functions ~is_list body in
      Ok
        (Ast_helper.Exp.let_ ~loc Nonrecursive
           [ Ast_helper.Vb.mk ~loc (logical_pattern pattern) rhs ]
           body)
  | Tmatch (value, cases) ->
      let* value = exp value in
      let* cases =
        Result.all
          (List.map cases ~f:(fun (pattern, body) ->
               let is_list =
                 shadow_list_projection is_list (logical_pattern_names pattern)
               in
               let functions =
                 shadow_logical_functions (logical_pattern_names pattern) functions
               in
               let* body = logical_expression ~functions ~is_list body in
               Ok (Ast_helper.Exp.case (logical_pattern pattern) body)))
      in
      Ok (Ast_helper.Exp.match_ ~loc value cases)
  | Tcast (value, typ) ->
      let* value = exp value in
      Ok (Ast_helper.Exp.constraint_ ~loc value (core_type ~at:loc typ))
  | Ttuple [] -> Ok (Ast_helper.Exp.construct ~loc { txt = Lident "()"; loc } None)
  | Ttuple values ->
      let* values = Result.all (List.map values ~f:exp) in
      Ok (Ast_helper.Exp.tuple ~loc (List.map values ~f:(fun value -> (None, value))))
  | Tquant (_, binders, _, body) ->
      let names = List.map binders ~f:(fun (id, _) -> id.S.pid_str) in
      let is_list = shadow_list_projection is_list names in
      let functions = shadow_logical_functions names functions in
      let* body = logical_expression ~functions ~is_list body in
      Ok
        (List.fold_right binders ~init:body ~f:(fun (id, typ) body ->
             apply
               (logical_helper ~loc [ "quantify" ])
               [ logical_lambda ~loc id typ body ]))
  | Tcomprehension ((id, typ), body) ->
      let is_list = shadow_list_projection is_list [ id.pid_str ] in
      let functions = shadow_logical_functions [ id.pid_str ] functions in
      let* body = logical_expression ~functions ~is_list body in
      Ok
        (apply
           (logical_helper ~loc [ "Set"; "of_predicate" ])
           [ logical_lambda ~loc id (Some typ) body ])
  | Tfield (base, Qid { pid_str = ("hd" | "tl") as field; _ }) when is_list base ->
      let* base = exp base in
      let id name = S.mk_id ~loc name in
      let callee =
        Ast_helper.Exp.ident ~loc
          { txt = longident (Qdot (Qdot (Qid (id "Stdlib"), id "List"), id field)); loc }
      in
      Ok (apply callee [ base ])
  | Tfield (value, field) ->
      let* value = exp value in
      Ok (Ast_helper.Exp.field ~loc value { txt = longident field; loc })
  | Trecord (base, fields) ->
      let* base =
        match base with
        | None -> Ok None
        | Some base -> Result.map (exp base) ~f:Option.some
      in
      let* fields =
        Result.all
          (List.map fields ~f:(fun (field, value) ->
               Result.map (exp value) ~f:(fun value ->
                   ( {
                       Location.txt = Longident.Lident field.S.pid_str;
                       loc = field.pid_loc;
                     },
                     value ))))
      in
      Ok (Ast_helper.Exp.record ~loc fields base)
  | Tattr (_, value) | Told value -> exp value

(** The environments extended with [logical_check_signature], with the environments they
    extend, most recent first. Logical expressions are checked in few environments, and
    typing the signature anew for each one dominated the translation. *)
let signature_environments : (Env.t * Env.t) list ref = ref []

(** Collection helpers are available only when their lexical carriers have the right
    arity. *)
let logical_check_interface env =
  let available name arity =
    Option.exists (find_type_by_name env name) ~f:(fun (_, declaration) ->
        declaration.Types.type_arity = arity)
  in
  let mapper =
    {
      Ast_mapper.default_mapper with
      typ =
        (fun self typ ->
          match typ.Parsetree.ptyp_desc with
          | Ptyp_constr ({ txt = Lident "integer"; loc }, [])
            when Option.is_none (find_type_by_name env "integer") ->
              Ast_helper.Typ.constr ~loc { txt = Lident "int"; loc } []
          | _ -> Ast_mapper.default_mapper.typ self typ);
      signature =
        (fun self items ->
          List.filter_map items ~f:(fun item ->
              let keep =
                match item.Parsetree.psig_desc with
                | Psig_module { pmd_name = { txt = Some "Set"; _ }; _ } ->
                    available "set" 1
                | Psig_module { pmd_name = { txt = Some "Finset"; _ }; _ } ->
                    available "finset" 1
                | Psig_module { pmd_name = { txt = Some "Map"; _ }; _ } ->
                    available "map" 2
                | _ -> true
              in
              Option.some_if keep (Ast_mapper.default_mapper.signature_item self item)));
    }
  in
  mapper.signature mapper (Parse.interface (Lexing.from_string logical_check_signature))

(** [env] with [logical_check_signature], typed once for each environment. *)
let with_logical_check_signature env =
  match List.Assoc.find !signature_environments env ~equal:phys_equal with
  | Some extended -> extended
  | None ->
      let extended =
        (Typemod.type_interface env (logical_check_interface env)).sig_final_env
      in
      signature_environments := List.take ((env, extended) :: !signature_environments) 64;
      extended

(** Types logical expressions before Raven erases reference element types. *)
let typed_logical_expression ?(is_list = fun _ -> false) ?(type_variables = []) env
    ~functions ~variables ?expected (term : S.term) =
  try
    (* The signature's values are generic, so its environment is shared across levels. *)
    let env = with_logical_check_signature env in
    (* A pass's local types have names of their own: annotations are mapped to them by
       name, and an environment can still hold those of an earlier pass over the term. *)
    let pass = Int.to_string (Types.get_id (Ctype.newvar ())) in
    Ctype.with_local_level (fun () ->
        let rec free_variables (seen, found) typ =
          let id = Types.get_id typ in
          if Set.mem seen id then (seen, found)
          else
            let seen = Set.add seen id in
            match Types.get_desc typ with
            | Tvar _ -> (seen, typ :: found)
            | _ -> Btype.fold_type_expr free_variables (seen, found) typ
        in
        let _, free =
          List.fold
            (List.map variables ~f:snd
            @ List.map type_variables ~f:snd
            @ Option.to_list expected)
            ~init:(Set.empty (module Int), [])
            ~f:free_variables
        in
        let scope = Ctype.create_scope () in
        let env, substitutions =
          List.fold
            (List.filter free ~f:(fun variable ->
                 Types.get_level variable = Btype.generic_level))
            ~init:(env, [])
            ~f:(fun (env, substitutions) variable ->
              let id =
                Ident.create_scoped ~scope
                  (Compiler_types.internal_name ~at:term.term_loc
                     ("logical_type_" ^ pass ^ "_" ^ Int.to_string (Types.get_id variable)))
              in
              let declaration = Ctype.new_local_type ~loc:term.term_loc Definition in
              let path = Path.Pident id in
              ( Env.add_type ~check:false id declaration env,
                (variable, path, Ctype.newconstr path []) :: substitutions ))
        in
        let placeholders =
          if List.is_empty substitutions then []
          else
            List.filter_map free ~f:(fun variable ->
                if Types.get_level variable = Btype.generic_level then None
                else
                  let name =
                    match Types.get_desc variable with Tvar name -> name | _ -> None
                  in
                  Some (variable, Ctype.newvar ?name ()))
        in
        (* Inference placeholders share the scope of the rigid source variables. *)
        let rec freeze typ =
          match
            List.find substitutions ~f:(fun (variable, _, _) ->
                Types.eq_type variable typ)
          with
          | Some (_, _, frozen) -> frozen
          | None ->
              begin match Types.get_desc typ with
              | Tvar _ ->
                  Option.value
                    (List.Assoc.find placeholders typ ~equal:Types.eq_type)
                    ~default:typ
              | Tunivar _ -> typ
              | desc -> Ctype.newty (Compiler_types.map_desc freeze desc)
              end
        in
        let env, annotation_aliases =
          List.fold type_variables ~init:(env, [])
            ~f:(fun (env, aliases) (name, original) ->
              let id =
                Ident.create_scoped ~scope
                  (Compiler_types.internal_name ~at:term.term_loc
                     ("logical_annotation_" ^ pass ^ "_" ^ name))
              in
              let declaration = Ctype.new_local_type ~loc:term.term_loc Definition in
              let declaration =
                { declaration with type_manifest = Some (freeze original) }
              in
              ( Env.add_type ~check:false id declaration env,
                (name, Path.Pident id, original) :: aliases ))
        in
        let rec restore typ =
          match Types.get_desc typ with
          | Tconstr (path, [], _) ->
              begin match
                List.find substitutions ~f:(fun (_, frozen, _) -> Path.same path frozen)
              with
              | Some (variable, _, _) -> variable
              | None ->
                  Option.value_map
                    (List.find annotation_aliases ~f:(fun (_, alias, _) ->
                         Path.same path alias))
                    ~default:typ
                    ~f:(fun (_, _, original) -> original)
              end
          | Tvar _ | Tunivar _ -> typ
          | desc -> Ctype.newty (Compiler_types.map_desc restore desc)
        in
        (* A variable's type, as an annotated parameter's, without a trivial quantifier. *)
        let value_type typ =
          match Types.get_desc typ with Tpoly (body, []) -> body | _ -> typ
        in
        let variables =
          List.map variables ~f:(fun (name, typ) -> (name, freeze (value_type typ)))
        in
        let expected = Option.map expected ~f:freeze in
        let functions = List.map variables ~f:fst @ functions in
        let* expression = logical_expression ~functions ~is_list term in
        let expression =
          if
            logical_list_literal term
            && Option.exists expected ~f:(fun typ ->
                match
                  Types.get_desc
                    (Ctype.expand_head env (Compiler_types.scheme_structure typ))
                with
                | Tconstr (path, [ _ ], _) ->
                    let sequence, _ = Env.find_type_by_name (Lident "sequence") env in
                    Path.same path sequence
                | _ -> false)
          then
            Ast_helper.Exp.apply ~loc:term.term_loc
              (logical_helper ~loc:term.term_loc [ "to_sequence" ])
              [ (Asttypes.Nolabel, expression) ]
          else expression
        in
        let mapper =
          {
            Ast_mapper.default_mapper with
            typ =
              (fun self typ ->
                match typ.Parsetree.ptyp_desc with
                | Ptyp_var name ->
                    let path =
                      Option.first_some
                        (List.find_map annotation_aliases ~f:(fun (bound, path, _) ->
                             Option.some_if (String.equal bound name) path))
                        (List.find_map substitutions ~f:(fun (variable, path, _) ->
                             match Types.get_desc variable with
                             | Tvar (Some bound) when String.equal bound name -> Some path
                             | _ -> None))
                    in
                    begin match path with
                    | Some (Pident id) ->
                        {
                          typ with
                          ptyp_desc =
                            Ptyp_constr
                              ({ txt = Lident (Ident.name id); loc = typ.ptyp_loc }, []);
                        }
                    | Some (Pdot _ | Papply _ | Pextra_ty _) | None -> typ
                    end
                | _ -> Ast_mapper.default_mapper.typ self typ);
          }
        in
        let expression =
          if List.is_empty substitutions && List.is_empty annotation_aliases then
            expression
          else mapper.expr mapper expression
        in
        let add env name typ =
          Env.add_value (Ident.create_local name)
            {
              Types.val_type = typ;
              val_kind = Val_reg;
              val_loc = term.term_loc;
              val_attributes = [];
              val_uid = Shape.Uid.internal_not_actually_unique;
            }
            env
        in
        let env =
          List.fold_right variables ~init:env ~f:(fun (name, typ) env -> add env name typ)
        in
        let env, expression =
          match expected with
          | None -> (env, expression)
          | Some expected ->
              let name = "caravan$logical$expected" in
              let argument =
                match Types.get_desc expected with
                | Tpoly _ -> expected
                | _ -> Btype.newgenty (Tpoly (expected, []))
              in
              let expected =
                Ctype.newty (Tarrow (Nolabel, argument, Predef.type_unit, Types.commu_ok))
              in
              let env = add env name expected in
              let application =
                Ast_helper.Exp.apply ~loc:term.term_loc
                  (Ast_helper.Exp.ident ~loc:term.term_loc
                     { txt = Lident name; loc = term.term_loc })
                  [ (Nolabel, expression) ]
              in
              (env, application)
        in
        let typed = Typecore.type_expression env expression in
        let typed =
          match (expected, typed.Typedtree.exp_desc) with
          | Some _, Texp_apply (_, [ (_, Arg expression) ]) -> expression
          | _ -> typed
        in
        let partial_match = ref None in
        let default = Tast_iterator.default_iterator in
        let iterator =
          {
            default with
            expr =
              (fun self expression ->
                begin match (expression.Typedtree.exp_desc, !partial_match) with
                | Texp_match (_, _, _, Partial), None ->
                    partial_match := Some expression.exp_loc
                | _ -> ()
                end;
                default.expr self expression);
          }
        in
        iterator.expr iterator typed;
        match !partial_match with
        | None when List.is_empty substitutions && List.is_empty annotation_aliases ->
            Ok typed
        | None ->
            let mapper =
              {
                Tast_mapper.default with
                expr =
                  (fun self expression ->
                    let expression = Tast_mapper.default.expr self expression in
                    { expression with exp_type = restore expression.exp_type });
              }
            in
            Ok (mapper.expr mapper typed)
        | Some at -> Error (Report.error Type at "A logical match must be exhaustive"))
  with exn -> (
    match Report.of_exn exn with
    | Some error -> Error error
    | None -> Error (Report.error Type term.term_loc (Stdlib.Printexc.to_string exn)))

let type_logical_expression ?is_list ?type_variables env ~functions ~variables ?expected
    term =
  Result.map
    (typed_logical_expression ?is_list ?type_variables env ~functions ~variables ?expected
       term) ~f:(fun expression -> expression.Typedtree.exp_type)

let infer_typed_logical_expression ?is_list ?type_variables env ~functions ~variables term
    =
  typed_logical_expression ?is_list ?type_variables env ~functions ~variables term

let infer_logical_expression ?is_list ?type_variables env ~functions ~variables term :
    (Types.type_expr, Report.error) Result.t =
  type_logical_expression ?is_list ?type_variables env ~functions ~variables term

let check_logical_expression ?is_list ?type_variables env ~functions ~variables ~expected
    term =
  Result.map
    (type_logical_expression ?is_list ?type_variables env ~functions ~variables ~expected
       term) ~f:(fun _ -> ())

(** Infer annotation variables through contract constraints without changing the native
    function's generalized variables. *)
let infer_ghost_bindings_with ~flexible ~auxiliary ~names env ~at ~parameters ~variables
    ~constraints declarations =
  let original_parameters = parameters in
  let original_variables = variables in
  let replacements =
    List.map flexible ~f:(fun variable ->
        let name = match Types.get_desc variable with Tvar name -> name | _ -> None in
        (variable, Ctype.newvar ?name ()))
  in
  let rec project typ =
    match List.Assoc.find replacements typ ~equal:Types.eq_type with
    | Some replacement -> replacement
    | None -> (
        match Types.get_desc typ with
        | Tvar _ | Tunivar _ -> typ
        | desc -> Ctype.newty (Compiler_types.map_desc project desc))
  in
  let parameters = List.map parameters ~f:project in
  let variables = List.map variables ~f:(fun (name, typ) -> (name, project typ)) in
  (* [names] name anonymous parameters for the annotations. *)
  let named =
    List.filter_map parameters ~f:(fun typ ->
        match Types.get_desc typ with Tvar (Some name) -> Some (name, typ) | _ -> None)
    @ List.filter_map names ~f:(fun (name, typ) ->
        Option.map
          (List.find parameters ~f:(Types.eq_type typ))
          ~f:(fun parameter -> (name, project parameter)))
    |> List.stable_dedup ~compare:(fun (left, _) (right, _) -> String.compare left right)
  in
  let rec free_variables (seen, found) typ =
    let id = Types.get_id typ in
    if Set.mem seen id then (seen, found)
    else
      let seen = Set.add seen id in
      match Types.get_desc typ with
      | Tvar _ | Tunivar _ -> (seen, typ :: found)
      | _ -> Btype.fold_type_expr free_variables (seen, found) typ
  in
  let variables_of types =
    List.fold types ~init:(Set.empty (module Int), []) ~f:free_variables |> snd
  in
  let split_types count typ =
    if Int.equal count 1 then Ok [ typ ]
    else
      match Types.get_desc typ with
      | Ttuple fields when Int.equal (List.length fields) count ->
          Ok (List.map fields ~f:snd)
      | _ -> Error (Report.error Type at "Expected jointly inferred ghost types")
  in
  match declarations with
  | [] when List.is_empty flexible -> Ok ([], named, [])
  | _ ->
      let annotation =
        match List.map declarations ~f:snd with
        | [] -> S.PTtyapp (Qid (S.mk_id ~loc:at "unit"), [])
        | [ annotation ] -> annotation
        | annotations -> S.PTtuple annotations
      in
      let* parsed = ocaml_type ~variables:named ~closed:false env ~at annotation in
      let* types =
        if List.is_empty declarations then Ok []
        else split_types (List.length declarations) parsed
      in
      let annotations = List.zip_exn (List.map declarations ~f:fst) types in
      let aliases =
        variables_of types
        |> List.filter_map ~f:(fun typ ->
            match Types.get_desc typ with
            | Tvar (Some name) -> Some (name, typ)
            | _ ->
                List.find_map named ~f:(fun (name, variable) ->
                    Option.some_if (Types.eq_type variable typ) (name, typ)))
        |> List.dedup_and_sort ~compare:(fun (left, _) (right, _) ->
            String.compare left right)
      in
      let inferred_variables = variables_of types in
      if
        List.is_empty flexible
        && List.for_all inferred_variables ~f:(fun variable ->
            List.exists original_parameters ~f:(Types.eq_type variable))
      then Ok (annotations, aliases, [])
      else
        let alias_bindings =
          List.mapi aliases ~f:(fun i (_, typ) ->
              ("caravan$ghost_type$" ^ Int.to_string i, typ))
        in
        let flexible_bindings =
          List.mapi replacements ~f:(fun i (_, typ) ->
              ("caravan$native_type$" ^ Int.to_string i, typ))
        in
        let bindings =
          List.map annotations ~f:(fun (id, typ) -> (id.S.pid_str, typ))
          @ alias_bindings @ flexible_bindings
        in
        let value name = S.mk_term (Tvar (Qid (S.mk_id ~loc:at name))) at in
        let result =
          match List.map bindings ~f:(fun (name, _) -> value name) with
          | [ result ] -> result
          | results -> S.mk_term (Ttuple results) at
        in
        let term =
          List.fold_right constraints ~init:result ~f:(fun constraint_ result ->
              S.mk_term
                (Tlet
                   ( { S.pat_desc = Pwild; pat_loc = constraint_.S.term_loc },
                     constraint_,
                     result ))
                at)
        in
        let* inferred =
          infer_logical_expression env ~functions:[] ~variables:(bindings @ variables)
            term
        in
        let* inferred = split_types (List.length bindings) inferred in
        let ghosts, inferred = List.split_n inferred (List.length declarations) in
        let solved_aliases, solved_flexible =
          List.split_n inferred (List.length aliases)
        in
        let unconstrained =
          List.zip_exn flexible solved_flexible
          |> List.filter ~f:(fun (_, typ) ->
              match Types.get_desc typ with
              | Tvar _ | Tunivar _ -> Types.get_level typ <> Btype.generic_level
              | _ -> false)
        in
        let rec restore_native typ =
          match
            List.find unconstrained ~f:(fun (_, inferred) -> Types.eq_type typ inferred)
          with
          | Some (original, _) -> original
          | None -> (
              match Types.get_desc typ with
              | Tvar _ | Tunivar _ -> typ
              | desc -> Ctype.newty (Compiler_types.map_desc restore_native desc))
        in
        let ghosts = List.map ghosts ~f:restore_native in
        let solved_aliases = List.map solved_aliases ~f:restore_native in
        let solved_flexible = List.map solved_flexible ~f:restore_native in
        let allowed =
          variables_of (original_parameters @ List.map original_variables ~f:snd)
        in
        let resolved types =
          List.for_all (variables_of types) ~f:(fun variable ->
              List.exists allowed ~f:(Types.eq_type variable))
        in
        (* The last [auxiliary] declarations only name type variables, where they can. *)
        let checked = List.take ghosts (List.length ghosts - auxiliary) in
        let unresolved =
          List.find (variables_of checked) ~f:(fun variable ->
              not (List.exists allowed ~f:(Types.eq_type variable)))
        in
        let* () =
          match unresolved with
          | None -> Ok ()
          | Some _ ->
              Error
                (Report.error Type at
                   "A ghost annotation's type variable cannot be inferred from the \
                    runtime parameters and contract")
        in
        Ok
          ( List.zip_exn (List.map declarations ~f:fst) ghosts,
            List.zip_exn (List.map aliases ~f:fst) solved_aliases
            |> List.filter ~f:(fun (_, typ) -> resolved [ typ ]),
            List.zip_exn flexible solved_flexible )

(** The type variable names of [t], without duplicates. *)
let pty_variable_names (t : S.pty) =
  let rec collect names (t : S.pty) =
    match t with
    | PTtyvar id -> id.S.pid_str :: names
    | PTtyapp (_, arguments) | PTtuple arguments ->
        List.fold arguments ~init:names ~f:collect
    | PTarrow (a, b) -> collect (collect names a) b
    | PTtyany | PTvariant _ -> names
  in
  List.dedup_and_sort (collect [] t) ~compare:String.compare

(** The types of the ghost [declarations] that [constraints] determine, the type variables
    their annotations name, and the solutions of [flexible]. An annotation's variable that
    the constraints leave open names the anonymous parameter that [names] gives it, as
    OCaml prints the function's type. *)
let infer_ghost_bindings ?(flexible = []) ?(auxiliary = 0) ?(names = []) env ~at
    ~parameters ~variables ~constraints declarations =
  let infer names =
    infer_ghost_bindings_with ~flexible ~auxiliary ~names env ~at ~parameters ~variables
      ~constraints declarations
  in
  let* ((_, aliases, _) as inferred) = infer [] in
  let written =
    List.concat_map declarations ~f:(fun (_, t) -> pty_variable_names t)
    |> List.dedup_and_sort ~compare:String.compare
  in
  let open_names =
    List.filter names ~f:(fun (name, variable) ->
        List.mem written name ~equal:String.equal
        && (not (List.Assoc.mem aliases name ~equal:String.equal))
        && not (List.exists aliases ~f:(fun (_, typ) -> Types.eq_type typ variable)))
  in
  if List.is_empty open_names then Ok inferred else infer open_names

let check_logical_function env ~functions = function
  | S.Proof_function
      {
        function_params;
        function_result;
        function_body;
        function_name;
        function_variant;
        _;
      } ->
      let* types =
        ocaml_types env ~at:function_name.pid_loc
          (List.map function_params ~f:snd @ [ function_result ])
      in
      let inputs, outputs = List.split_n types (List.length function_params) in
      let variables =
        List.map2_exn function_params inputs ~f:(fun (id, _) typ -> (id.S.pid_str, typ))
      in
      let expected = List.hd_exn outputs in
      let* () =
        check_logical_expression env ~functions ~variables ~expected function_body
      in
      Result.all_unit
        (List.map function_variant ~f:(fun measure ->
             Result.map (infer_logical_expression env ~functions ~variables measure)
               ~f:(fun _ -> ())))
  | _ -> Ok ()

(** Compiler paths retain the identity selected by lexical module aliases. *)
let normalize_value_path env ~at path =
  try Ok (Env.normalize_value_path (Some at) env path)
  with exn -> (
    match Report.of_exn exn with
    | Some error -> Error error
    | None -> Error (Report.error Type at (Stdlib.Printexc.to_string exn)))

let value_path env q =
  try
    let path, _ = Env.find_value_by_name (longident q) env in
    Some (Env.normalize_value_path None env path)
  with Stdlib.Not_found -> None

(** The type of the value [q] in [env], if there is one. *)
let value_type env q =
  try
    let _, value = Env.find_value_by_name (longident q) env in
    Some value.Types.val_type
  with Stdlib.Not_found -> None

let mutex_context_path env =
  let id name = S.mk_id ~loc:Location.none name in
  value_path env (S.Qdot (Qdot (Qid (id "Ghost"), id "Mutex"), id "context"))

let is_mutex_context ?trusted env q =
  Option.exists trusted ~f:(fun expected ->
      Option.exists (value_path env q) ~f:(Path.same expected))

let module_path env q =
  try
    let path, _ = Env.find_module_by_name (longident q) env in
    Some (Env.normalize_module_path None env path)
  with Stdlib.Not_found -> None

(** The modules [env] opens, the latest first, without the initially opened [Stdlib]. *)
let opened_modules env =
  let rec opens acc : Env.summary -> Path.t list = function
    | Env_empty -> List.rev acc
    | Env_open (rest, path) ->
        let acc =
          match path with
          | Pident id when String.equal (Ident.name id) "Stdlib" -> acc
          | _ -> Env.normalize_module_path None env path :: acc
        in
        opens acc rest
    | Env_value (rest, _, _)
    | Env_type (rest, _, _)
    | Env_extension (rest, _, _)
    | Env_module (rest, _, _, _)
    | Env_modtype (rest, _, _)
    | Env_class (rest, _, _)
    | Env_cltype (rest, _, _)
    | Env_not_aliasable (rest, _)
    | Env_constraints (rest, _)
    | Env_copy_types rest
    | Env_persistent (rest, _)
    | Env_value_unbound (rest, _, _)
    | Env_module_unbound (rest, _, _) ->
        opens acc rest
  in
  opens [] (Env.summary env)

(** The prefix of the constructor patterns that name an exception by its key, whatever the
    scope. *)
let exception_constructor_prefix = "caravan$exception$"

let constructor env q =
  try Some (Env.find_constructor_by_name (longident q) env)
  with Stdlib.Not_found -> None
