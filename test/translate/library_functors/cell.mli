(** A trusted cell whose contents a module's invariant bounds, as a functor over it. *)

type t

module type INV = sig
  type key

  (*@ predicate inv (k : key) (x : int) *)
end

module Spec (I : INV) : sig
  (*@ predicate cell (c : t) (k : I.key) *)

  val make : int -> t
  (*@ r = make v [k : I.key]
      requires I.inv k v
      ensures cell r k *)

  val set : t -> int -> unit
  (*@ set c v [k : I.key]
      requires cell c k && I.inv k v
      ensures cell c k *)
end
