(* Operations without contracts, used with different refinements. *)
module type Ops = sig
  type t
  type ('x, 'fn) fn

  val get : ('x, t -> int) fn
  (** [get c] is the contents of [c]. *)

  val put : ('x, int -> t -> unit) fn
  (** [put v c] stores [v] in [c]. *)
end
