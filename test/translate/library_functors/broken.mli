(** A functor whose contract does not type. *)

module type S = sig
  type t
end

module Make (X : S) : sig
  val size : X.t -> int
  (*@ r = size x
      ensures r = true *)
end
