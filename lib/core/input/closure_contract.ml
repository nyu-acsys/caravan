(** The contract of a function applying closures under a closure specification: its call
    clause, given that the closure satisfies the specification. *)

open Base
module S = Caravan_spec.Spec_ast

(** The prefix of the names of the functions that apply closures under a specification. *)
let apply_prefix = "caravan_apply_"

(** The keyword of the annotation stating, in a signature, the contract of the member
    applying closures under the specification that follows it: [closure]'s length, so that
    its terms keep their places. *)
let applies_keyword = "applies"

(** [text] with its first [from] replaced by [into]. *)
let swap ~from ~into text =
  let start = Option.value_exn (String.substr_index text ~pattern:from) in
  String.prefix text start ^ into ^ String.drop_prefix text (start + String.length from)

(** The text, a closure specification's, as one stating its member's contract. *)
let applying = swap ~from:"closure" ~into:applies_keyword

(** The text of a member's contract as the closure specification it restates. *)
let restated = swap ~from:applies_keyword ~into:"closure"

(** Whether [text], an annotation's, states such a contract. *)
let is_applies text =
  match String.split_on_chars (String.lstrip text) ~on:[ ' '; '\n'; '\t'; '\r' ] with
  | keyword :: _ -> String.equal keyword applies_keyword
  | [] -> false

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

(** The contract of the function [name] applying closures under [spec], whose predicate
    [holds] names. *)
let apply ~name ~holds (spec : S.closure_spec) =
  let at = spec.closure_name.pid_loc in
  let h = header spec in
  let parameters = List.map spec.closure_params ~f:fst in
  let (closure, _), others = closure_parameter spec in
  let holds =
    List.fold parameters ~init:(S.mk_term (Tvar holds) at) ~f:(fun f x ->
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
          hd_name = S.mk_id ~loc:h.hd_name.pid_loc name;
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

(** The contract of a signature's member applying closures under [spec]. *)
let member (spec : S.closure_spec) =
  apply
    ~name:(apply_prefix ^ spec.closure_name.pid_str)
    ~holds:(S.Qid spec.closure_name) spec
