(* A partial application whose call's choice names a caller variable that the closure
   does not capture. *)
let rec iter (f : 'a -> unit) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      iter f rest
(*@ iter f xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list) (remaining : 'a list)
    requires inv seen xs
    ensures inv (seen @ xs) []
    callback () = f x
      requires match xs with [] -> false | y :: _ -> y === x && inv seen xs
      ensures match xs with [] -> false | _ :: rest -> inv (seen @ [x]) rest *)

let bump (total : int ref) (_ : int) = total := !total + 1
(*@ bump total x
    requires own total.contents n && n < max_int
    ensures own total.contents (n + 1) *)

let count (values : int list) =
  let total = ref 0 in
  iter (bump total) values;
  !total
(*@ r = count values
    requires List.length values <= max_int
    ensures r = List.length values *)
