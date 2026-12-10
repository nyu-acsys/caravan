(* A lambda using a local function. *)
type counter = unit -> int

let make () : counter =
  let step x = x + 1 in
  fun () -> step 0
