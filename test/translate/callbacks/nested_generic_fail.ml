(* Nested callback clauses of generic functions, violated: by a client passing the nested
   callback too long a list, and by a worker whose lambda two levels up does not check the
   bound. [check_all] is verified in nested_generic.ml. *)
let check_all (n : int) (v : 'a) (iter : ('a list -> unit) -> unit) =
  if n >= 1 then iter (fun xs -> assert (List.length xs <= n))
(*@ check_all n v iter
    callback () = iter k begin
      requires n >= 1
      callback () = k xs
        requires List.length xs <= n
    end *)
(*@ trusted *)

let wrong () = check_all 1 3 (fun k -> k [ 3; 4 ])
(*@ wrong () *)

let unchecked (bound : int) (v : 'a) (h : (('a -> unit) -> unit) -> unit) =
  h (fun k -> k v)
(*@ unchecked bound v h
    callback () = h m begin
      callback () = m k begin
        callback () = k x
          requires 1 < bound
      end
    end *)
