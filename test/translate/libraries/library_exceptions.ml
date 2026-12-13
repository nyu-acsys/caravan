(* A client of a library whose contract names another library's exception. *)

let next n = try Bounded.incr n with Errors.Codes.Overflow -> 0
(*@ r = next n
    requires n >= 0
    ensures r >= 0 *)
