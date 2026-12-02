(** Variants: the termination measures of recursive logical functions, lemmas and pure
    functions with proof code, checked as Raven's [decreases]. A measure's components are
    ordered as Raven orders their types: integers, or data by their subterms. *)

open Base
open Translate_context

(** That a recursive [what] at [at] states a [variant]. *)
let require ~what ~recursive ~at (variant : Caravan_spec.Spec_ast.term list) =
  if recursive && List.is_empty variant then
    error at (Printf.sprintf "A recursive %s needs a variant" what)
  else Ok ()

(** The measure that [variant] states, in [env]. *)
let decreases env (variant : Caravan_spec.Spec_ast.term list) =
  State.all variant ~f:(Spec_terms.formula env)
