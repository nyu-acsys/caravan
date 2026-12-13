(* A call clause that a producer of its closures does not satisfy. *)
type stream = unit -> node
and node = Nil | Cons of int * stream

let rec count n = fun () -> if n <= 0 then Nil else Cons (n, count (n - 1))
(*@ r = count n ()
    ensures match r with
      | Nil -> n <= 0
      | Cons (x, rest) -> x = n && counting (n - 1) rest *)
