(* An implicit ghost parameter that the contract does not use is reported. *)
let first (xs : int list) = match xs with [] -> 0 | x :: _ -> x
(*@ r = first xs [extra [@implicit] : int]
    requires xs <> [] *)
