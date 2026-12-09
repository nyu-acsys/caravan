(* A clause nested two levels deep that names a parameter of the enclosing function: the
   worker's lambda for the middle callback captures it, and passes it on to the inner
   callback, which the client's lambda takes it through. *)
let run (bound : int) (h : ((int -> unit) -> unit) -> unit) =
  h (fun k -> if 1 < bound then k 1)
(*@ run bound h
    callback () = h m begin
      callback () = m k begin
        callback () = k x
          requires x < bound
      end
    end *)

let client () = run 5 (fun m -> m (fun x -> ()))
(*@ client () *)
