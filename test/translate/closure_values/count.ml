(* Closures in a monomorphic stream: each tail is a partial application. *)
type stream = unit -> node
and node = Nil | Cons of int * stream

let rec count n = fun () -> if n <= 0 then Nil else Cons (n, count (n - 1))
(*@ r = count n ()
    ensures match r with Nil -> n <= 0 | Cons (x, _) -> x = n *)
