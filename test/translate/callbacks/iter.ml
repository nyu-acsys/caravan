(* A higher-order function verified once against its callback contract, and a client
   passing a lambda that captures a reference. *)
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
    callback () = f x
      requires inv seen
      ensures inv (seen @ [x]) *)

let nonempty (xs : int list) =
  let touched = ref false in
  iter (fun _ -> touched := true) xs;
  !touched
(*@ r = nonempty xs
    ensures r = (xs <> []) *)
