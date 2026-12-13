(* Proof steps inside lambdas, which name the lambda's own variables and the caller's:
   its ghost names, through the choices or the steps alone, and its runtime variables. *)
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

let count_named (total : int ref) (values : int list) =
  iter
    (fun x ->
      let old = !total in
      total := old + 1)
    values
(*@ count_named total values
    requires own total.contents n && n + List.length values <= max_int
    ensures own total.contents (n + List.length values) *)
