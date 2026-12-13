(* A callback that takes a callback: the worker passes a lambda for the nested callback.
   Clients pass a named function, which names its callback differently, its partial
   application, a lambda capturing a variable, and a lambda forwarding its callback to the
   named function. *)
let run (h : (int -> unit) -> unit) = h (fun x -> assert (x > 0))
(*@ run h
    callback () = h k begin
      callback () = k x
        requires x > 0
    end *)

let twice (f : int -> unit) =
  f 1;
  f 2
(*@ twice f
    callback () = f y
      requires y > 0 *)

let named () = run twice
(*@ named () *)

let repeat (n : int) (f : int -> unit) =
  if n > 0 then begin
    f n;
    f n
  end
(*@ repeat n f
    callback () = f y
      requires y > 0 *)

let partial (m : int) = run (repeat m)
(*@ partial m *)

let capturing (n : int) = run (fun g -> if n > 0 then g n)
(*@ capturing n *)

let forwarding () = run (fun g -> twice g)
(*@ forwarding () *)
