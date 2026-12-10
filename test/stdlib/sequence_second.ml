let second (s : int Seq.t) =
  match s () with
  | Seq.Nil -> 0
  | Seq.Cons (_, rest) -> ( match rest () with Seq.Nil -> 0 | Seq.Cons (y, _) -> y)
(*@ r = second s
    requires Seq.persistent s [ 5; 7 ]
    ensures r = 7 *)

let first () =
  let s = List.to_seq [ 1; 2 ] in
  match s () with Seq.Nil -> 0 | Seq.Cons (x, _) -> x
(*@ r = first ()
    ensures r = 1 *)
