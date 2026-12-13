let first (default : 'a) (xs : 'a list) = match xs with [] -> default | x :: _ -> x
let exists (xs : int list) = xs <> []
let beyond (x : int) = x
