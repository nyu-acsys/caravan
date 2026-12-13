(* Clients of the trusted contracts of [Stdlib.Queue]: first in, first out. *)
let fifo () =
  let q = Queue.create () in
  Queue.push 1 q;
  Queue.push 2 q;
  let n = Queue.length q in
  let a = Queue.pop q in
  let b = Queue.pop q in
  assert (n = 2 && a = 1 && b = 2 && Queue.is_empty q)
(*@ fifo ()
    raises Queue.Empty -> false *)

let drained () =
  let q = Queue.create () in
  match Queue.pop q with (_ : int) -> assert false | exception Queue.Empty -> ()
(*@ drained () *)

let moved () =
  let q1 = Queue.create () in
  let q2 = Queue.create () in
  Queue.push 1 q1;
  Queue.push 2 q2;
  Queue.transfer q1 q2;
  assert (Queue.is_empty q1 && Queue.pop q2 = 2 && Queue.pop q2 = 1)
(*@ moved ()
    raises Queue.Empty -> false *)
