(* Inline annotations: proof steps in a higher-order function and in a lambda, and
   choices written after the call, with and without a carried value. *)
let rec iter (f : 'a -> unit) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x
      (*@ Ghost.scope (fun step ->
        Stdlib_model.List.length_append seen xs;
        let result = step () in
        result) *);
      iter f rest
      (*@ Ghost.scope (fun step ->
        Stdlib_model.List.append_assoc seen [x] rest;
        let result = step () in
        Stdlib_model.List.append_assoc seen [x] rest;
        result) *)
(*@ proof Stdlib_model.List.append_empty seen *)
(*@ manual *)
(*@ iter f xs [seen [@implicit] : 'a list = []] [whole [@implicit] : 'a list = xs]
    given inv (seen : 'a list) (whole : 'a list)
    requires inv seen whole && seen @ xs === whole
    ensures inv whole whole
    callback () = f x
      requires inv seen whole && List.length seen < List.length whole
      ensures inv (seen @ [x]) whole *)

let count (values : int list) =
  let total = ref 0 in
  iter
    (fun _ ->
      total := !total + 1
      (*@ Ghost.scope (fun step ->
        let result = step () in
        Stdlib_model.List.length_append seen [x];
        result) *))
    values
  (*@ given inv seen whole =
        own total.contents (List.length seen) && List.length whole <= max_int *);
  !total
(*@ manual *)
(*@ r = count values
    requires List.length values <= max_int
    ensures r = List.length values *)

let count_from (total : int ref) (values : int list) =
  let _initial =
    !total
    (*@ Ghost.Carry.scope (fun read () ->
      let result = read () in
      (result, result)) *)
  in
  iter
    (fun _ ->
      total := !total + 1
      (*@ Ghost.scope (fun step ->
        let result = step () in
        Stdlib_model.List.length_append seen [x];
        result) *))
    values
(*@ with carried start
    given inv seen whole =
      own total.contents (start + List.length seen) && start + List.length whole <= max_int *)
(*@ manual *)
(*@ count_from total values
    requires own total.contents n && n + List.length values <= max_int
    ensures own total.contents (n + List.length values) *)
