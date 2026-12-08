(* A spawned function without a contract, specified at the spawn. *)
let work (cell : int ref) = cell := 1

let client () =
  let cell = ref 0 in
  let d =
    Domain.spawn (fun () -> work cell)
    (*@ given pre = own cell.contents 0
      given post r = own cell.contents 1 *)
  in
  Domain.join d;
  !cell
(*@ r = client () ensures r = 1 *)
