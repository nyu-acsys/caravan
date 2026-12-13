(* A generic function with nested callback clauses: the interface of the nested
   callback's arguments is a member of the function's, whose value dictionaries it uses. *)
let check_all (n : int) (v : 'a) (iter : ('a list -> unit) -> unit) =
  if n >= 1 then iter (fun xs -> assert (List.length xs <= n))
(*@ check_all n v iter
    callback () = iter k begin
      requires n >= 1
      callback () = k xs
        requires List.length xs <= n
    end *)

let client () = check_all 1 3 (fun k -> k [ 3 ])
(*@ client () *)

let flags () = check_all 2 true (fun k -> k [ true ])
(*@ flags () *)

let deliver (k : int list -> unit) = k [ 1 ]
(*@ deliver k [n [@implicit] : int]
    requires n >= 1
    callback () = k xs
      requires List.length xs <= n *)

let named () = check_all 1 3 deliver
(*@ named () *)

(* Two levels deep, where the worker's lambda for the middle callback is generic too. *)
let run (bound : int) (v : 'a) (h : (('a -> unit) -> unit) -> unit) =
  h (fun k -> if 1 < bound then k v)
(*@ run bound v h
    callback () = h m begin
      callback () = m k begin
        callback () = k x
          requires 1 < bound
      end
    end *)

let deep () = run 5 true (fun m -> m (fun x -> ()))
(*@ deep () *)
