(* A nested callback clause that names a parameter of the enclosing function: the
   worker's closure for the nested callback determines the value, which the client's
   lambda learns through its own callback. *)
let check_all (bound : int) (iter : (int -> unit) -> unit) =
  iter (fun x -> assert (x < bound))
(*@ check_all bound iter
    requires bound > 2
    callback () = iter k begin
      requires bound > 2
      callback () = k x
        requires x < bound
    end *)

let client () =
  check_all 10 (fun k ->
      k 1;
      k 2)
(*@ client () *)
