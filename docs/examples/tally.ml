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

let count (values : int list) =
  let total = ref 0 in
  iter (fun _ -> total := !total + 1) values;
  !total
(*@ r = count values
    requires List.length values <= max_int
    ensures r = List.length values *)

let count_seen (values : int list) =
  let total = ref 0 in
  iter (fun _ -> total := !total + 1) values;
  !total
(*@ r = count_seen values
    requires List.length values <= max_int
    ensures r = List.length values *)

let bump (total : int ref) (_ : int) = total := !total + 1
(*@ bump total x
    requires own total.contents n && n < max_int
    ensures own total.contents (n + 1) *)

let count_named (values : int list) =
  let total = ref 0 in
  iter (bump total) values;
  !total
(*@ r = count_named values
    requires List.length values <= max_int
    ensures r = List.length values *)

let each (f : int -> unit) (values : int list) = iter f values
(*@ each f values
    given step (seen : int list) (remaining : int list)
    requires step [] values
    ensures step values []
    callback () = f x [seen [@implicit] : int list] [remaining [@implicit] : int list]
      requires match remaining with [] -> false | y :: _ -> y === x && step seen remaining
      ensures match remaining with [] -> false | _ :: rest -> step (seen @ [x]) rest *)

let count_each (values : int list) =
  let total = ref 0 in
  each (fun _ -> total := !total + 1) values;
  !total
(*@ r = count_each values
    requires List.length values <= max_int
    ensures r = List.length values *)
