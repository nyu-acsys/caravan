(* A callback that may raise a declared exception, which the higher-order function passes
   on, and clients that handle it or declare it. *)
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

let has_negative (values : int list) =
  try
    iter (fun v -> if v < 0 then raise Stop else ()) values;
    false
  with Stop -> true

let stop_at_negative (values : int list) =
  iter (fun v -> if v < 0 then raise Stop else ()) values
(*@ stop_at_negative values
    raises Stop *)
