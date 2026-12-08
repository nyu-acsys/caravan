(* A lambda calling the function's own callback, its choice naming the function's given
   predicate; the client pins the bound through it. *)
let apply (r : int ref) f =
  let v = !r in
  r := f v
(*@ apply r f
    given key (k : int)
    requires bounded r k && key k
    ensures bounded r k && key k
    callback y = f x
      requires key k && 0 <= x && x <= k
      ensures key k && 0 <= y && y <= k *)

let twice (r : int ref) g = apply r (fun x -> g (g x))
(*@ twice r g
    given pin (k : int)
    requires bounded r k && pin k
    ensures bounded r k && pin k
    callback y = g x
      requires pin k && 0 <= x && x <= k
      ensures pin k && 0 <= y && y <= k *)

let client (r : int ref) = twice r (fun x -> if x < 10 then x + 1 else x)
(*@ client r
    requires bounded r 10
    ensures bounded r 10 *)
