(** A library whose contract raises an exception of another library, Errors. *)

val incr : int -> int
(*@ r = incr n
    ensures r = n + 1
    raises Errors.Codes.Overflow -> n = max_int *)
