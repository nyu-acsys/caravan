(* Only module types: the module is its own interface. *)
module type Ops = sig
  type t
  type ('x, 'fn) fn

  val clamp : ('x, t -> int) fn
  (*@ result = clamp c ensures result >= 0 *)
end
