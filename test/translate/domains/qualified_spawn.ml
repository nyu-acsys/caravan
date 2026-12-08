(* Spawned functions of another module, without facades. *)
module M = struct
  let work (cell : int ref) = cell := !cell + 1
  (*@ work cell
      requires own cell.contents n && n < max_int
      ensures own cell.contents (n + 1) *)

  let unit_work () = 1
  (*@ r = unit_work () ensures r = 1 *)
end

let lambda () =
  let cell = ref 7 in
  let domain = Domain.spawn (fun () -> M.work cell) in
  Domain.join domain;
  !cell
(*@ result = lambda () ensures result = 8 *)

let named () = Domain.join (Domain.spawn M.unit_work)
(*@ result = named () ensures result = 1 *)
