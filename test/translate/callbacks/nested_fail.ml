(* The function passed for a callback with nested callbacks calls its callback with a
   value that the nested clause does not admit. *)
let run (h : (int -> unit) -> unit) = h (fun x -> assert (x > 0))
(*@ run h
    callback () = h k begin
      callback () = k x
        requires x > 0
    end *)

let twice (k : int -> unit) = k 0
(*@ twice k
    callback () = k x *)

let client () = run twice
(*@ client () *)
