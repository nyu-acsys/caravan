(* Nested callback clauses that name a parameter of the enclosing function, violated: by a
   client calling the nested callback beyond the value, by a worker whose function for it
   needs more, and by a worker that does not establish the callback's precondition.
   [check_all] is verified in nested_outer.ml. *)
let check_all (bound : int) (iter : (int -> unit) -> unit) =
  iter (fun x -> assert (x < bound))
(*@ check_all bound iter
    requires bound > 2
    callback () = iter k begin
      requires bound > 2
      callback () = k x
        requires x < bound
    end *)
(*@ trusted *)

let client () =
  check_all 10 (fun k ->
      k 1;
      k 3)
(*@ client () *)

let stricter (bound : int) (iter : (int -> unit) -> unit) =
  iter (fun x -> assert (x < bound - 1))
(*@ stricter bound iter
    callback () = iter k begin
      callback () = k x
        requires x < bound
    end *)

let unestablished (bound : int) (iter : (int -> unit) -> unit) =
  iter (fun x -> assert (x < bound))
(*@ unestablished bound iter
    requires bound > 0
    callback () = iter k begin
      requires bound > 2
      callback () = k x
        requires x < bound
    end *)
