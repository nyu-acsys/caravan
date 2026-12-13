exception Negative

let count_list (values : int list) =
  let total = ref 0 in
  List.iter (fun _ -> total := !total + 1) values;
  !total
(*@ r = count_list values
    requires List.length values <= max_int
    ensures r = List.length values *)

let count_until_negative (values : int list) =
  let total = ref 0 in
  (try List.iter (fun x -> if x < 0 then raise Negative else total := !total + 1) values
   with Negative -> ());
  !total
(*@ r = count_until_negative values
    requires List.length values <= max_int
    ensures 0 <= r && r <= List.length values *)
