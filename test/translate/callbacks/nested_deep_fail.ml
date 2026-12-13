(* Callbacks nested more than one level deep, called against their clauses: by a worker,
   by a client's innermost lambda, by a named function whose nested clause is stronger
   than the one it is passed for, and three levels deep. [run] and [run3] are verified in
   nested_deep.ml. *)
let run (h : ((int -> unit) -> unit) -> unit) = h (fun k -> k 1)
(*@ run h
    callback () = h m begin
      callback () = m k begin
        callback () = k x
          requires x > 0
      end
    end *)
(*@ trusted *)

let worker (h : ((int -> unit) -> unit) -> unit) = h (fun k -> k 0)
(*@ worker h
    callback () = h m begin
      callback () = m k begin
        callback () = k x
          requires x > 0
      end
    end *)

let lambda () = run (fun m -> m (fun x -> assert (x > 1)))
(*@ lambda () *)

let greater (x : int) = assert (x > 1)
(*@ greater x
    requires x > 1 *)

let middle (m : (int -> unit) -> unit) = m greater
(*@ middle m
    callback () = m k begin
      callback () = k x
        requires x > 1
    end *)

let stronger () = run middle
(*@ stronger () *)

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
(*@ trusted *)

let three () = run3 (fun p -> p (fun k -> k 0))
(*@ three () *)
