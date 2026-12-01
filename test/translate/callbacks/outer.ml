(* A callback clause that names an explicit parameter of the function, which bounds the
   client's count. *)
let rec iter_bounded (f : 'a -> unit) (xs : 'a list) (bound : int) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      iter_bounded f rest bound
(*@ iter_bounded f xs bound [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list)
    requires inv seen && List.length (seen @ xs) <= bound
    ensures inv (seen @ xs)
    callback () = f x
      requires inv seen && List.length seen < bound
      ensures inv (seen @ [x]) *)

let count (values : int list) =
  let total = ref 0 in
  iter_bounded (fun _ -> total := !total + 1) values max_int;
  !total
(*@ r = count values
    requires List.length values <= max_int
    ensures r = List.length values *)
