(* An operation without a contract. *)
module type Ops = sig
  type t
  type ('x, 'fn) fn

  val get : ('x, t -> int) fn
end
