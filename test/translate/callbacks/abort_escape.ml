(* A choice that does not rule out exceptions escaping a function that declares none. *)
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

let last_before_negative (values : int list) =
  let last = ref 0 in
  (try iter (fun v -> if v < 0 then raise Stop else last := v) values with Stop -> ());
  !last
(*@ r = last_before_negative values
    ensures r >= 0 *)
