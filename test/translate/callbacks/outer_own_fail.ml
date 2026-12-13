(* The client's lambda writes another reference than the one it passes. *)
let apply (cell : int ref) (f : unit -> unit) = f ()
(*@ apply cell f
    requires exists n : int. own cell.contents n
    ensures exists n : int. own cell.contents n
    callback () = f ()
      requires exists n : int. own cell.contents n
      ensures exists n : int. own cell.contents n *)

let client () =
  let c = ref 0 in
  let d = ref 0 in
  apply c (fun () -> d := 1)
