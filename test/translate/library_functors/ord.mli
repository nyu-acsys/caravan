(** A functor whose contract needs no proof. *)

module type ORDERED = sig
  type t

  val compare : t -> t -> int
end

module Sign (O : ORDERED) : sig
  val sign : O.t -> O.t -> int
  (*@ r = sign a b
      ensures -1 <= r && r <= 1 *)
end
