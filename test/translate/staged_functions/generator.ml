(* A generator draining a queue, as a partial application of a staged function. *)
type 'a gen = unit -> 'a option

let to_gen q : _ gen =
 fun () -> match Queue.pop q with exception Queue.Empty -> None | x -> Some x
(*@ r = to_gen q ()
    requires Queue.queue q values
    ensures match values with
      | [] -> r === None && Queue.queue q []
      | y :: rest -> r === Some y && Queue.queue q rest *)

let drain () =
  let q = Queue.create () in
  Queue.push 1 q;
  Queue.push 2 q;
  let next = to_gen q in
  let a = next () in
  let b = next () in
  let c = next () in
  (a, b, c)
(*@ r = drain ()
    ensures r === (Some 1, Some 2, None) *)
