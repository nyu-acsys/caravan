(* Functions passed for a callback with nested callbacks call their callback with values
   that the nested clause does not admit: a named function and a lambda. [run] is verified
   in nested.ml. *)
let run (h : (int -> unit) -> unit) = h (fun x -> assert (x > 0))
(*@ run h
    callback () = h k begin
      callback () = k x
        requires x > 0
    end *)
(*@ trusted *)

let twice (k : int -> unit) = k 0
(*@ twice k
    callback () = k x *)

let named () = run twice
(*@ named () *)

let lambda (n : int) = run (fun g -> if n >= 0 then g n)
(*@ lambda n *)
