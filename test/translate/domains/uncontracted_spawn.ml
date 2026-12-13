(* A spawned function without a contract. *)
let work (cell : int ref) = cell := 1

let client () =
  let cell = ref 0 in
  let d = Domain.spawn (fun () -> work cell) in
  Domain.join d
