(* Pure functions whose proofs need lemmas: their procedures prove their contracts, which
   their functions then assume, once a variant shows that they terminate. *)
let rec rev_onto (xs : 'a list) (ys : 'a list) =
  match xs with [] -> ys | x :: rest -> rev_onto rest (x :: ys)
(*@ Ghost.scope (fun step ->
            append_assoc (reverse rest) [x] ys;
            let result = step () in
            result) *)
(*@ manual *)

let rev (xs : 'a list) = rev_onto xs []
(*@ proof append_empty (reverse xs) *)

let pair (x : int) (y : int) = rev_onto [ x ] [ y ]
