(* A nested callback clause that names a parameter of the enclosing function. *)
let check_all (bound : int) (iter : (int -> unit) -> unit) =
  iter (fun x -> assert (x < bound))
(*@ check_all bound iter
    callback () = iter k begin
      callback () = k x
        requires x < bound
    end *)
