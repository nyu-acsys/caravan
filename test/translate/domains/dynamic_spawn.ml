(* A task chosen at run time. *)
let work () = 1

(*@ r = work () ensures r = 1 *)
let other () = 2

(*@ r = other () ensures r = 2 *)
let client flag = Domain.join (Domain.spawn (if flag then work else other))
(*@ r = client flag ensures r > 0 *)
