(* A counter: a lambda whose state the first stage creates, exposed through the
   closure specification's parameter. *)
type counter = unit -> int

let make () : counter =
  let r = ref 0 in
  fun () ->
    r := !r + 1;
    !r

let use () =
  let c = make () in
  let a = c () in
  let b = c () in
  b - a
(*@ d = use ()
    ensures d = 1 *)
