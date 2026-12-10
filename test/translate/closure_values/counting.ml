(* A closure specification describing the tails of a stream, and a call of one. *)
type stream = unit -> node
and node = Nil | Cons of int * stream

let rec count n = fun () -> if n <= 0 then Nil else Cons (n, count (n - 1))
(*@ r = count n ()
    ensures match r with
      | Nil -> n <= 0
      | Cons (x, rest) -> x = n && counting (n - 1) rest *)

let second () =
  match count 2 () with
  | Nil -> 0
  | Cons (_, rest) -> ( match rest () with Nil -> 0 | Cons (y, _) -> y)
(*@ r = second ()
    ensures r = 1 *)
