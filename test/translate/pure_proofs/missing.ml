let rec rev_onto (xs : 'a list) (ys : 'a list) =
  match xs with [] -> ys | x :: rest -> rev_onto rest (x :: ys)
(*@ Ghost.scope (fun step ->
            append_assoc (reverse rest) [x] ys;
            let result = step () in
            result) *)
(*@ manual *)
