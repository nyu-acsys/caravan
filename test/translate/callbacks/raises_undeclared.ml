(* A client that lets a callback's exception escape without declaring it. *)
exception Stop

let rec iter (f : 'a -> unit) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      iter f rest
(*@ iter f xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list)
    requires inv seen
    ensures inv (seen @ xs)
    raises Stop
    callback () = f x
      requires inv seen
      ensures inv (seen @ [x])
      raises Stop *)

let stop_at_negative (values : int list) =
  iter (fun v -> if v < 0 then raise Stop else ()) values
(*@ stop_at_negative values
    ensures true *)
