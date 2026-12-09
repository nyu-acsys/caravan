(* A callback that takes a callback: the worker passes a lambda for the nested callback,
   and the client passes a named function with a callback of its own. *)
let run (h : (int -> unit) -> unit) = h (fun x -> assert (x > 0))
(*@ run h
    callback () = h k begin
      callback () = k x
        requires x > 0
    end *)

let twice (k : int -> unit) =
  k 1;
  k 2
(*@ twice k
    callback () = k x
      requires x > 0 *)

let client () = run twice
(*@ client () *)
