type t

(*@ predicate holds (c : t) (v [@implicit] : int) *)

val make : int -> t
(*@ c = make v ensures holds c v *)

module Reader : sig
  val get : t -> int
  (*@ r = atomic get c
      atomic requires holds c v
      atomic ensures r = v && holds c v *)
end

module Refined : Ops_intf.Ops with type t := t with type ('x, 'fn) fn := 'fn
(*@ r = atomic get c
    atomic requires holds c v
    atomic ensures r = v && holds c v *)
