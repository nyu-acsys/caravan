(* A function-valued parameter needs a callback clause. *)
let twice (f : int -> int) (x : int) = f (f x)
(*@ r = twice f x *)
