(* Floats are passed through, as a timeout is, and are the same value logically. *)
let pick (first : bool) (a : float) (b : float) = if first then a else b
(*@ r = pick first a b ensures if first then r === a else r === b *)

let forward ?(timeoutf : float option) (a : float) =
  match timeoutf with None -> a | Some b -> pick false a b
(*@ r = forward timeoutf a ensures match timeoutf with None -> r === a | Some b -> r === b *)
