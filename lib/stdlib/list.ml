(* The verified implementations of the supported subset of [Stdlib.List]: the standard
   library's own definitions, checked against the contracts of list.mli by
   [caravan --check-stdlib]. *)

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

(* The standard library's iteri passes its callback to a local helper; here the helper
   is a function of its own, with a contract. *)
let rec iteri_from (f : int -> 'a -> unit) (i : int) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f i x;
      iteri_from f (i + 1) rest
(*@ iteri_from f i xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires i = List.length seen && List.length seen + List.length xs <= max_int
    requires inv seen xs
    ensures inv (seen @ xs) []
    raises e -> abort e
    callback () = f j x
      requires inv seen xs
      requires match xs with [] -> false | y :: _ -> y === x && j = List.length seen
      ensures match xs with [] -> false | _ :: rest -> inv (seen @ [x]) rest
      raises e -> abort e *)
(*@ with { seen = seen @ [x] } *)
(*@ Ghost.scope (fun step ->
            append_singleton seen x;
            let result = step () in
            append_assoc seen [x] rest;
            result) *)
(*@ proof append_empty seen *)
(*@ manual *)

let iteri f xs = iteri_from f 0 xs
(*@ given inv seen remaining = inv seen remaining
    given abort e = abort e *)

let rec fold_left f acc xs =
  match xs with [] -> acc | x :: rest -> fold_left f (f acc x) rest
(*@ with { seen = seen @ [x] } *)
(*@ Ghost.scope (fun step ->
            let result = step () in
            append_assoc seen [x] rest;
            result) *)
(*@ proof append_empty seen *)
(*@ manual *)

let rec map f xs =
  match xs with
  | [] -> []
  | x :: rest ->
      let y = f x in
      y :: map f rest
(*@ with { seen = seen @ [x]; mapped = mapped @ [y] } *)
(*@ Ghost.scope (fun step ->
            let result = step () in
            append_assoc seen [x] rest;
            append_assoc mapped [y] result;
            result) *)
(*@ proof append_empty seen; append_empty mapped *)
(*@ manual *)

let rec fold_right f xs acc =
  match xs with
  | [] -> acc
  | x :: rest ->
      let folded =
        fold_right f rest acc
        (*@ with { before = before @ [x] } *)
        (*@ Ghost.scope (fun step ->
                    append_assoc before [x] rest;
                    let result = step () in
                    result) *)
      in
      f x folded
(*@ proof append_empty before *)
(*@ manual *)

let rec for_all f xs = match xs with [] -> true | x :: rest -> f x && for_all f rest
(*@ with { seen = seen @ [x] } *)
(*@ manual *)

let rec exists f xs = match xs with [] -> false | x :: rest -> f x || exists f rest
(*@ with { seen = seen @ [x] } *)
(*@ manual *)

let rec to_seq_aux l () =
  match l with [] -> Seq.Nil | x :: tail -> Seq.Cons (x, to_seq_aux tail)
(*@ r = to_seq_aux l ()
    ensures match l with
      | [] -> r === Seq.Nil
      | v :: rest ->
          (match r with
           | Seq.Nil -> false
           | Seq.Cons (x, tail) -> x === v && Seq.persistent tail rest) *)

let to_seq l = to_seq_aux l

let[@tail_mod_cons] rec of_seq seq =
  match seq () with
  | Seq.Nil -> []
  | Seq.Cons (x1, seq) ->
      begin match seq () with
      | Seq.Nil -> [ x1 ]
      | Seq.Cons (x2, seq) -> x1 :: x2 :: of_seq seq
      end
