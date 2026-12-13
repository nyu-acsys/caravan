(* Functions whose bodies are functions: their contracts are written for the full
   application, and partial applications are called later. *)
let adder n = fun x -> x + n
(*@ r = adder n x
    requires 0 <= n && n <= 100 && 0 <= x && x <= 100
    ensures r = x + n *)

type 'a source = unit -> 'a option

let constant n : _ source = fun () -> Some n
(*@ r = constant n ()
    ensures r === Some n *)

let sums k =
  let add = adder (k + 1) in
  add 4 + add 5
(*@ r = sums k
    requires 0 <= k && k <= 10
    ensures r = 2 * k + 11 *)

let repeated () =
  let next = constant 3 in
  (next (), next ())
(*@ r = repeated ()
    ensures r === (Some 3, Some 3) *)
