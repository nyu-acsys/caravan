(* The verified implementations of the supported subset of [Stdlib.List]: the standard
   library's own definitions, checked against the contracts of list.mli by
   [caravan --check-stdlib]. The sequence conversions have no implementation here: their
   contracts stay trusted. *)

let rec length_aux len values =
  match values with [] -> len | _ :: rest -> length_aux (len + 1) rest
(*@ result = length_aux len values pure
    requires 0 <= len && len + List.length values <= max_int
    ensures result === len + List.length values *)

let length values = length_aux 0 values

let rec rev_append xs ys =
  match xs with [] -> ys | x :: rest -> rev_append rest (x :: ys)
(*@ Ghost.scope (fun step ->
            append_assoc (reverse rest) [x] ys;
            let result = step () in
            result) *)
(*@ manual *)

let rev xs = rev_append xs []
(*@ proof append_empty (reverse xs) *)
(*@ manual *)

let rec iter f xs =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      iter f rest
(*@ with { seen = seen @ [x] } *)
(*@ Ghost.scope (fun step ->
            let result = step () in
            append_assoc seen [x] rest;
            result) *)
(*@ proof append_empty seen *)
(*@ manual *)

let rec fold_left f acc xs =
  match xs with [] -> acc | x :: rest -> fold_left f (f acc x) rest
(*@ with { seen = seen @ [x] } *)
(*@ Ghost.scope (fun step ->
            let result = step () in
            append_assoc seen [x] rest;
            result) *)
(*@ proof append_empty seen *)
(*@ manual *)
