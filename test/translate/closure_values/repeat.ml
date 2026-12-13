(* Closures in a polymorphic stream. *)
type 'a stream = unit -> 'a node
and 'a node = Nil | Cons of 'a * 'a stream

let rec repeat x = fun () -> Cons (x, repeat x)
(*@ r = repeat x ()
    ensures match r with Nil -> false | Cons (y, _) -> y === x *)

let first () = match repeat 3 () with Nil -> 0 | Cons (y, _) -> y
(*@ r = first ()
    ensures r = 3 *)
