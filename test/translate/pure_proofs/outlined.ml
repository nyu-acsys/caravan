(* A proof outline is proof code as well. *)
let rec rev_onto_outlined (xs : 'a list) (ys : 'a list) =
  match xs with [] -> ys | x :: rest -> rev_onto_outlined rest (x :: ys)
