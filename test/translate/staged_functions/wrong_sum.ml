(* A partial application captures its argument where it is bound. *)
let adder n = fun x -> x + n
(*@ r = adder n x
    requires 0 <= n && n <= 100 && 0 <= x && x <= 100
    ensures r = x + n *)

let shifted k =
  let add = adder k in
  let k = k + 1 in
  add k
(*@ r = shifted k
    requires 0 <= k && k <= 10
    ensures r = 2 * k + 2 *)
