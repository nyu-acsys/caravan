(* The standard library's sequences are values of the program's closure type. *)
let rec repeat x : _ Seq.t = fun () -> Seq.Cons (x, repeat x)
(*@ r = repeat x ()
    ensures match r with Seq.Nil -> false | Seq.Cons (y, _) -> y === x *)

let back xs = List.of_seq (List.to_seq xs)
(*@ r = back xs
    ensures r === xs *)
