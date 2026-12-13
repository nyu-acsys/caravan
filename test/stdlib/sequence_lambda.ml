(* Sequences from lambdas, polymorphic, as the standard library's List.of_seq takes. *)
let rec cycle l () =
  match l with [] -> Seq.Nil | x :: rest -> Seq.Cons (x, fun () -> cycle rest ())
(*@ r = cycle l ()
    ensures match l with
      | [] -> r === Seq.Nil
      | v :: rest ->
          (match r with
           | Seq.Nil -> false
           | Seq.Cons (x, tail) -> x === v && Seq.persistent tail rest) *)

let back l = List.of_seq (fun () -> cycle l ())
(*@ result = back l
    ensures result === l *)
