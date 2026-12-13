(* Calling a closure found in data needs a closure specification that it satisfies. *)
let rec repeat x : _ Seq.t = fun () -> Seq.Cons (x, repeat x)
(*@ r = repeat x ()
    ensures match r with Seq.Nil -> false | Seq.Cons (y, _) -> y === x *)

let second () =
  match repeat 3 () with
  | Seq.Nil -> 0
  | Seq.Cons (_, rest) -> ( match rest () with Seq.Nil -> 0 | Seq.Cons (y, _) -> y)
(*@ r = second ()
    ensures r = 3 *)
