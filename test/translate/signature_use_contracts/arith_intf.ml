(* Operations without contracts, used with different refinements. *)
module type Arith = sig
  type ('x, 'fn) fn

  val pick : ('x, int -> int -> int) fn
end
