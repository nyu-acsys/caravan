(* A higher-order function passing its callback on to another one. *)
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

let each (g : 'a -> unit) (xs : 'a list) = iter g xs
(*@ each g xs [seen [@implicit] : 'a list = []]
    given step (seen : 'a list)
    requires step seen
    ensures step (seen @ xs)
    callback () = g x
      requires step seen
      ensures step (seen @ [x]) *)

let nonempty (xs : int list) =
  let touched = ref false in
  each (fun _ -> touched := true) xs;
  !touched
(*@ r = nonempty xs
    ensures r = (xs <> []) *)
