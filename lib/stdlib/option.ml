(* The verified implementations of the supported subset of [Stdlib.Option]: the standard
   library's own definitions, checked against the contracts of option.mli by
   [caravan --check-stdlib]. *)

let map f o = match o with None -> None | Some v -> Some (f v)
let iter f o = match o with None -> () | Some v -> f v
