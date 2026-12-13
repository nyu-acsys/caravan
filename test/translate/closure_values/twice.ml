(* A one-shot closure called twice. *)
type thunk = unit -> int

let make () : thunk =
  let r = ref 5 in
  fun () ->
    let v = !r in
    r := 0;
    v

let both () =
  let t = make () in
  let a = t () in
  let b = t () in
  a + b
