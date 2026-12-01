(* Clients whose choices name the carried value: the initial count, alone or with a
   bound. *)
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

let count_from (total : int ref) (values : int list) =
  let _initial = !total in
  iter (fun _ -> total := !total + 1) values
(*@ count_from total values
    requires own total.contents n && n + List.length values <= max_int
    ensures own total.contents (n + List.length values) *)

let count_bounded (total : int ref) (values : int list) =
  let _initial = !total in
  iter (fun _ -> total := !total + 1) values
(*@ count_bounded total values
    requires own total.contents n && n + List.length values <= max_int
    ensures own total.contents (n + List.length values) *)
