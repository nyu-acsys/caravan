(* A one-shot closure: its call clause consumes the reference's ownership. *)
type thunk = unit -> int

let make () : thunk =
  let r = ref 5 in
  fun () ->
    let v = !r in
    r := 0;
    v

let first () =
  let t = make () in
  t ()
(*@ k = first ()
    ensures k = 5 *)
