(* An operation with a contract of its own. *)
module type Arith = sig
  type ('x, 'fn) fn

  val pick : ('x, int -> int -> int) fn
  (*@ r = pick a b ensures true *)
end
