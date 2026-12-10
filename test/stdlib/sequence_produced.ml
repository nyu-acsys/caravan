let rec counted l () =
  match l with [] -> Seq.Nil | x :: tail -> Seq.Cons (x, counted tail)
(*@ r = counted l ()
    ensures match l with
      | [] -> r === Seq.Nil
      | v :: rest ->
          (match r with
           | Seq.Nil -> false
           | Seq.Cons (x, tail) -> x === v && Seq.persistent tail rest) *)

let make l = counted l
(*@ result = make l
    ensures Seq.persistent result l *)

let back (l : int list) = List.of_seq (make l)
(*@ result = back l
    ensures result = l *)
