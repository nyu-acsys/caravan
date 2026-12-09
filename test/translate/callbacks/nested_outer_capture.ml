(* A function passed for a nested callback whose clause names a value of the enclosing
   function learns it only by capturing it under its name: this lambda's [b] is not
   related to the value. *)
let check_all (bound : int) (iter : (int -> unit) -> unit) =
  let b = bound in
  iter (fun x -> assert (x < b))
(*@ check_all bound iter
    callback () = iter k begin
      callback () = k x
        requires x < bound
    end *)
