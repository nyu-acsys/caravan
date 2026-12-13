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
