(* A lambda that raises, with the choice of abort left out, which makes it false. *)
exception Stop

let rec iter (f : 'a -> unit) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      iter f rest
(*@ iter f xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list)
    given abort (e : exn)
    requires inv seen
    ensures inv (seen @ xs)
    raises e -> abort e
    callback () = f x
      requires inv seen
      ensures inv (seen @ [x])
      raises e -> abort e *)

let has_negative (values : int list) =
  try
    iter (fun v -> if v < 0 then raise Stop else ()) values;
    false
  with Stop -> true
