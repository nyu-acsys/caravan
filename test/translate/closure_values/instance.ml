(* A producer at an instance cannot fill a polymorphic sequence's tail. *)
let rec count n : int Seq.t =
 fun () -> if n <= 0 then Seq.Nil else Seq.Cons (n, count (n - 1))
(*@ r = count n ()
    ensures match r with Seq.Nil -> n <= 0 | Seq.Cons (x, _) -> x = n *)
