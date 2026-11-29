(* A callback contract naming the whole list, through an accumulator with a default, and a
   client whose lambda's proof bounds its count. *)
let rec iter (f : 'a -> unit) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      iter f rest
(*@ iter f xs [seen [@implicit] : 'a list = []] [whole [@implicit] : 'a list = xs]
    given inv (seen : 'a list) (whole : 'a list)
    requires inv seen whole && seen @ xs === whole
    ensures inv whole whole
    callback () = f x
      requires inv seen whole && List.length seen < List.length whole
      ensures inv (seen @ [x]) whole *)

let count (values : int list) =
  let total = ref 0 in
  iter (fun _ -> total := !total + 1) values;
  !total
(*@ r = count values
    requires List.length values <= max_int
    ensures r = List.length values *)

(* A choice that names a variable of the caller's that the lambda does not use. *)
let count_values (values : int list) =
  let total = ref 0 in
  iter (fun _ -> total := !total + 1) values;
  !total
(*@ r = count_values values
    requires List.length values <= max_int
    ensures r = List.length values *)

(* A polymorphic caller. *)
let count_any values =
  let total = ref 0 in
  iter (fun _ -> total := !total + 1) values;
  !total
(*@ r = count_any values
    requires List.length values <= max_int
    ensures r = List.length values *)
