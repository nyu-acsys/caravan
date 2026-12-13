(* Without type annotations, the types of a given predicate's and an implicit parameter's
   'a come from the function's inferred type and its contract. *)
let rec iter f xs =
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

let count values =
  let total = ref 0 in
  iter (fun _ -> total := !total + 1) values;
  !total
(*@ r = count values
    requires List.length values <= max_int
    ensures r = List.length values *)
