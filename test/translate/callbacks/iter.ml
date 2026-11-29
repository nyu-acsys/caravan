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

(* A named function, and a partial application whose supplied argument the choice names. *)
let skip (_ : int) = ()
let walk (xs : int list) = iter skip xs
(*@ walk xs *)

let set_flag (flag : bool ref) (_ : int) = flag := true
(*@ set_flag flag x
    requires own flag.contents v
    ensures own flag.contents true *)

let touch (xs : int list) =
  let flag = ref false in
  iter (set_flag flag) xs;
  !flag
(*@ r = touch xs
    ensures r = (xs <> []) *)
