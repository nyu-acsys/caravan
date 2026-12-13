(* Closures in the standard library's sequences. *)
let rec repeat x : _ Seq.t = fun () -> Seq.Cons (x, repeat x)
(*@ r = repeat x ()
    ensures match r with Seq.Nil -> false | Seq.Cons (y, _) -> y === x *)

let first () = match repeat 3 () with Seq.Nil -> 0 | Seq.Cons (y, _) -> y
(*@ r = first ()
    ensures r = 3 *)
