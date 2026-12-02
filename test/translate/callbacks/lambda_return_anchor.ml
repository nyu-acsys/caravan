(* On return at (code) needs a lambda. *)
let not_a_lambda (values : int list) = List.length values
(*@ r = not_a_lambda values
    requires List.length values <= max_int
    ensures true *)
