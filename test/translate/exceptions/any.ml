(* Raises clauses that bind the exception cover any exception, with an arbitrary assertion
   about it. *)
exception Stop
exception Bad of int

let pick (n : int) = if n < 0 then raise (Bad n) else if n = 0 then raise Stop else n
(*@ r = pick n
    ensures r = n && n > 0
    raises e -> (e = Stop && n = 0) || n < 0 *)

let caller (n : int) = try pick n with Stop -> 1
(*@ r = caller n
    ensures r >= 1
    raises e -> n < 0 *)
