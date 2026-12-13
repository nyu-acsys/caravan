(* A counter stepping by two, against a specification stepping by one. *)
type counter = unit -> int

let make () : counter =
  let r = ref 0 in
  fun () ->
    r := !r + 2;
    !r

let use () =
  let c = make () in
  let a = c () in
  let b = c () in
  b - a
(*@ d = use ()
    ensures d = 1 *)
