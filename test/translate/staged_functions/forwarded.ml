(* A partial application bound by [let], passed on as a callback. *)
let couple n = fun x -> (n, x)
(*@ r = couple n x
    ensures r === (n, x) *)

let apply (f : 'a -> 'b) (x : 'a) = f x
(*@ r = apply f x
    given post (x : 'a) (r : 'b)
    ensures post x r
    callback r = f x
      ensures post x r *)

let paired k =
  let m = k + 1 in
  let p = couple m in
  let a, _ = p 1 in
  apply p a
(*@ r = paired k
    requires k < max_int
    ensures r === (k + 1, k + 1) *)
