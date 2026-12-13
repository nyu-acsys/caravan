let update (r : int ref) f =
  let v = !r in
  r := f v
(*@ update r f
    given key (k : int)
    requires bounded r k && key k
    ensures bounded r k && key k
    callback y = f x
      requires key k && 0 <= x && x <= k
      ensures key k && 0 <= y && y <= k *)

let add_one (r : int ref) = update r (fun x -> if x < 10 then x + 1 else x)
(*@ add_one r
    requires bounded r 10
    ensures bounded r 10 *)
