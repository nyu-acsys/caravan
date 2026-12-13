(* A higher-order function that passes on whatever its callback raises, with a given
   predicate about the exception, which clients choose (a fact, or resources) or leave
   out when nothing escapes. *)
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

(* Leaving out the choice of abort makes it false: the lambda raises nothing, and nothing
   escapes. *)
let touch_all (values : int list) = iter (fun _ -> ()) values
(*@ touch_all values
    ensures true *)

let last_before_negative (values : int list) =
  let last = ref 0 in
  (try iter (fun v -> if v < 0 then raise Stop else last := v) values with Stop -> ());
  !last
(*@ r = last_before_negative values
    ensures r >= 0 *)
