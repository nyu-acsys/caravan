(* A callback clause that owns a field of the function's own parameter, which a client's
   lambda captures. *)
let apply (cell : int ref) (f : unit -> unit) = f ()
(*@ apply cell f
    requires exists n : int. own cell.contents n
    ensures exists n : int. own cell.contents n
    callback () = f ()
      requires exists n : int. own cell.contents n
      ensures exists n : int. own cell.contents n *)

let client () =
  let c = ref 0 in
  apply c (fun () -> c := 1)
