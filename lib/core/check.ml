(** Verifying OCaml files: reading, translating, and verifying with Raven. *)

open Base
module R = Raven_api

let same_place (at : Location.t) (l : R.Loc.t) =
  let same (p : Lexing.position) (q : Lexing.position) =
    String.equal p.pos_fname q.pos_fname && p.pos_cnum = q.pos_cnum
  in
  same at.loc_start (R.Loc.start l) && same at.loc_end (R.Loc.stop l)

(** [d], saying what failed if it is the failure of a check the translation generated. *)
let explain (origins : Translate_context.origin list) (d : R.Diagnostic.t) :
    R.Diagnostic.t =
  let explain_message message =
    let timeout = ". The solver timed out (see --smt-timeout)" in
    if String.is_suffix d.message ~suffix:timeout then message ^ timeout else message
  in
  let origin =
    List.find origins ~f:(fun o ->
        same_place o.at d.loc && Option.exists d.code ~f:(Poly.equal o.code))
  in
  match origin with
  | Some { message; related = []; _ } -> { d with message = explain_message message }
  | Some { message; related; _ } ->
      {
        d with
        message = explain_message message;
        related =
          List.map related ~f:(fun (at, related_message) ->
              { R.Diagnostic.related_loc = Report.loc at; related_message });
      }
  | None -> d

(** Type errors in explicit proof files belong to the user; errors in generated syntax,
    runtime types, or constructs outside the user's files belong to Caravan. *)
let blame ~explicit_proof_files (d : R.Diagnostic.t) : R.Diagnostic.t =
  let user_file =
    let file = (R.Loc.start d.loc).pos_fname in
    List.exists [ ".ml"; ".mli"; Source.proof_extension; Source.legacy_proof_extension ]
      ~f:(fun suffix -> String.is_suffix file ~suffix)
  in
  let explicit_proof =
    List.mem explicit_proof_files (R.Loc.start d.loc).pos_fname ~equal:String.equal
  in
  let generated =
    match d.kind with
    | Type when explicit_proof -> false
    | Type | Syntax | Internal -> true
    | _ -> not user_file
  in
  match d.severity with
  | Error when generated ->
      {
        d with
        kind = Internal;
        message =
          "Caravan generated Raven that Raven rejects, a bug in Caravan; Raven says: "
          ^ d.message;
      }
  | _ -> d

type result = {
  file : string;
  verified : bool;
  diagnostics : R.Diagnostic.t list;
  dependencies : string list;
  annotations : Editor_annotations.t list;
  members : Editor_members.member list;
}

type progress = { phase : R.Progress.phase; result : result }

type prepared = {
  file : string;
  program : R.Program.t;
  origins : Translate_context.origin list;
  warnings : R.Diagnostic.t list;
  explicit_proof_files : string list;
  dependencies : string list;
  annotations : Editor_annotations.t list;
  members : Editor_members.member list;
}

let sibling_dependencies file =
  let base = Stdlib.Filename.remove_extension file in
  [
    file;
    base ^ ".mli";
    base ^ Source.proof_extension;
    base ^ Source.legacy_proof_extension;
  ]

let source_dependencies (source : Source.t) =
  sibling_dependencies source.file
  @ source.project_dependencies
  @ List.map source.libraries ~f:(fun library ->
      library.Source.library.scope.location.loc_start.pos_fname)
  @ List.map source.proof_scopes.declarations ~f:(fun entry ->
      entry.Proof_scopes.name.pid_loc.loc_start.pos_fname)
  |> List.filter ~f:(fun file -> not (String.is_empty file))
  |> List.dedup_and_sort ~compare:String.compare

let analyze ?origin ?(discover_dependencies = true) ~include_dirs file =
  let ( let* ) result f = Result.bind result ~f in
  let* source = Source.load ~include_dirs ~discover_dependencies ?origin file in
  let* scopes = Program_scopes.run source in
  Ok (source, scopes, Editor_annotations.collect scopes, Editor_members.collect scopes)

let prepare_scopes ~history (source, scopes, annotations, members) =
  let ( let* ) result f = Result.bind result ~f in
  let* program, origins, warnings =
    Translate.program_with_diagnostics ~history ~scopes source
  in
  let legacy_proof =
    Option.filter source.proof_file
      ~f:(String.is_suffix ~suffix:Source.legacy_proof_extension)
  in
  let warnings =
    Option.value_map legacy_proof ~default:warnings ~f:(fun file ->
        Report.warning (Source.file_start file)
          (Printf.sprintf "The proof file extension %s is deprecated; rename it to %s"
             Source.legacy_proof_extension
             (Stdlib.Filename.remove_extension file ^ Source.proof_extension))
        :: warnings)
  in
  let explicit_proof_files =
    List.filter_map source.proof_scopes.declarations ~f:(fun entry ->
        match entry.Proof_scopes.declaration with
        | Caravan_spec.Spec_ast.Proof_lemma _ ->
            Some entry.name.pid_loc.loc_start.pos_fname
        | _ when Option.is_some entry.scope.owner ->
            Some entry.name.pid_loc.loc_start.pos_fname
        | _ -> None)
  in
  Ok
    {
      file = source.file;
      program;
      origins;
      warnings;
      explicit_proof_files;
      dependencies = source_dependencies source;
      annotations;
      members;
    }

let prepare ?(discover_dependencies = true) ~include_dirs ~history file =
  Result.bind
    (analyze ~include_dirs ~discover_dependencies file)
    ~f:(prepare_scopes ~history)

let verify_prepared ?selection ?cache_dir ?on_progress ~collect_members ~smt_timeout
    prepared =
  let explain diagnostic =
    blame ~explicit_proof_files:prepared.explicit_proof_files
      (explain prepared.origins diagnostic)
  in
  (* Cache the last snapshot so an aborted run retains its unfinished checks. *)
  let latest = ref prepared.members in
  let update (snapshot : R.Progress.t) =
    let snapshot =
      match snapshot.phase with
      | Final ->
          let recorded check =
            List.exists snapshot.checks ~f:(Editor_members.same_check check)
          in
          {
            snapshot with
            checks =
              snapshot.checks
              @ List.filter
                  (List.concat_map !latest ~f:(fun member -> member.Editor_members.checks))
                  ~f:(fun check -> not (recorded check));
          }
      | Typed | Scheduled | Progress -> snapshot
    in
    let members =
      Editor_members.project prepared.members snapshot |> fun members ->
      match selection with
      | None -> members
      | Some selection ->
          Editor_members.selected_status selection members |> Editor_members.summarize
    in
    latest := members;
    match snapshot.phase with
    | Final -> ()
    | Typed | Scheduled | Progress ->
        Option.iter on_progress ~f:(fun send ->
            send
              {
                phase = snapshot.phase;
                result =
                  {
                    file = prepared.file;
                    verified = false;
                    diagnostics =
                      prepared.warnings @ List.map snapshot.diagnostics ~f:explain;
                    dependencies = prepared.dependencies;
                    annotations =
                      (match snapshot.phase with
                      | Typed -> prepared.annotations
                      | _ -> []);
                    members;
                  };
              })
  in
  let result =
    let on_progress =
      if collect_members || Option.is_some on_progress then Some update else None
    in
    let select_member =
      Option.map selection ~f:(Editor_members.selected_check prepared.members)
    in
    R.verify ?select_member
      ~options:{ R.default_options with smt_timeout }
      ?cache_dir ?on_progress prepared.program
  in
  ( result.verified,
    prepared.warnings @ List.map result.diagnostics ~f:explain,
    Editor_members.finish ~verified:result.verified !latest )

let verify ?only ?cache_dir ?on_progress ~collect_members ~smt_timeout prepared =
  let selection =
    match only with
    | None -> Ok None
    | Some name -> Result.map (Editor_members.select prepared.members name) ~f:Option.some
  in
  match selection with
  | Error error ->
      ( false,
        prepared.warnings @ [ Report.to_diagnostic error ],
        Editor_members.finish ~verified:false prepared.members )
  | Ok selection ->
      verify_prepared ?selection ?cache_dir ?on_progress ~collect_members ~smt_timeout
        prepared

(** Structured verification results shared by the command line and editors. *)
let analysis_error file error =
  {
    file;
    verified = false;
    diagnostics = [ Report.to_diagnostic error ];
    dependencies = sibling_dependencies file;
    annotations = [];
    members = [];
  }

let annotations_only ?(discover_dependencies = true) ~include_dirs file =
  match analyze ~include_dirs ~discover_dependencies file with
  | Error error -> analysis_error file error
  | Ok (source, _, annotations, members) ->
      {
        file;
        verified = false;
        diagnostics = [];
        dependencies = source_dependencies source;
        annotations;
        members;
      }

let run ?only ?cache_dir ?on_progress ?(collect_members = true)
    ?(discover_dependencies = true) ~include_dirs ~history ~smt_timeout file =
  match analyze ~include_dirs ~discover_dependencies file with
  | Error error -> analysis_error file error
  | Ok ((source, _, annotations, members) as analysis) ->
      begin match prepare_scopes ~history analysis with
      | Error error ->
          {
            file;
            verified = false;
            diagnostics = [ Report.to_diagnostic error ];
            dependencies = source_dependencies source;
            annotations;
            members;
          }
      | Ok prepared ->
          let verified, diagnostics, members =
            verify ?only ?cache_dir ?on_progress ~collect_members ~smt_timeout prepared
          in
          {
            file;
            verified;
            diagnostics;
            dependencies = prepared.dependencies;
            annotations = prepared.annotations;
            members;
          }
      end

(** The human-readable command line, including the generated-program escape hatch. *)
let file ?only ?cache_dir ?(discover_dependencies = true) ~include_dirs ~history ~emit_rav
    ~smt_timeout file =
  if emit_rav then (
    match prepare ~include_dirs ~discover_dependencies ~history file with
    | Error error ->
        Report.print error;
        false
    | Ok prepared ->
        List.iter prepared.warnings ~f:Report.print_diagnostic;
        Logs.app (fun m -> m "%a" R.Program.pr prepared.program);
        true)
  else
    let result =
      run ?only ?cache_dir ~collect_members:false ~include_dirs ~discover_dependencies
        ~history ~smt_timeout file
    in
    List.iter result.diagnostics ~f:Report.print_diagnostic;
    if result.verified then Logs.app (fun m -> m "Verification successful.");
    result.verified

(** Checks the standard library's modules that have an implementation or a proof, each as
    a program of its own: its implementation against its contracts, with its models and
    lemmas. [modules] restricts this to those named, unless empty. *)
let standard_library ?cache_dir ~history ~emit_rav ~smt_timeout modules =
  let check name =
    let file = Source.standard_file name ".ml" in
    match
      Result.bind
        (analyze ~origin:(Standard_module name) ~include_dirs:[] file)
        ~f:(prepare_scopes ~history)
    with
    | Error error ->
        Report.print error;
        false
    | Ok prepared ->
        List.iter prepared.warnings ~f:Report.print_diagnostic;
        if emit_rav then begin
          Logs.app (fun m -> m "%a" R.Program.pr prepared.program);
          true
        end
        else
          let verified, diagnostics, _ =
            verify ?cache_dir ~collect_members:false ~smt_timeout prepared
          in
          List.iter diagnostics ~f:Report.print_diagnostic;
          verified
  in
  let unknown =
    List.filter modules ~f:(fun name ->
        not (List.mem Source.checked_standard_modules name ~equal:String.equal))
  in
  let selected =
    if List.is_empty modules then Source.checked_standard_modules
    else
      List.filter Source.checked_standard_modules
        ~f:(List.mem modules ~equal:String.equal)
  in
  List.iter unknown ~f:(fun name ->
      Logs.err (fun m ->
          m "The bundled standard library has no checked module %s; it has %s" name
            (String.concat ~sep:", " Source.checked_standard_modules)));
  (* Every module is checked, also after one that fails. *)
  let verified =
    List.is_empty unknown && List.for_all ~f:Fn.id (List.map selected ~f:check)
  in
  if verified && not emit_rav then Logs.app (fun m -> m "Verification successful.");
  verified
