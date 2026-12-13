(* Callbacks nested more than one level deep. [run] passes a lambda taking a callback;
   clients pass a named function and a lambda, each passing on a function for the
   innermost callback. [run3] nests three levels deep. *)
let run (h : ((int -> unit) -> unit) -> unit) = h (fun k -> k 1)
(*@ run h
    callback () = h m begin
      callback () = m k begin
        callback () = k x
          requires x > 0
      end
    end *)

let positive (x : int) = assert (x > 0)
(*@ positive x
    requires x > 0 *)

let middle (m : (int -> unit) -> unit) = m positive
(*@ middle m
    callback () = m k begin
      callback () = k x
        requires x > 0
    end *)

let named () = run middle
(*@ named () *)

let lambda () = run (fun m -> m (fun x -> assert (x > 0)))
(*@ lambda () *)

let run3 (h : (((int -> unit) -> unit) -> unit) -> unit) =
  h (fun m -> m (fun x -> assert (x > 0)))
(*@ run3 h
    callback () = h p begin
      callback () = p m begin
        callback () = m k begin
          callback () = k x
            requires x > 0
        end
      end
    end *)

let three () = run3 (fun p -> p (fun k -> k 2))
(*@ three () *)
