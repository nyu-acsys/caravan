(* The function passed for a nested callback whose clause names a value of the enclosing
   function must capture that value itself. *)
let check_all (bound : int) (iter : (int -> unit) -> unit) =
  let b = bound in
  iter (fun x -> assert (x < b))
(*@ check_all bound iter
    callback () = iter k begin
      callback () = k x
        requires x < bound
    end *)
