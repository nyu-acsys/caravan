(* A clause nested more than one level deep may not yet name the enclosing function's
   values. *)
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
