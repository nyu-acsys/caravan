A function whose body is a function has the arity of both, its contract is written for
the full application, and a partial application bound by let is a value its later calls
apply:

  $ caravan --shh staged.ml
  Verification successful.

A generator over a queue, drained by a client:

  $ caravan --shh generator.ml
  Verification successful.

A let-bound partial application passed on as a callback:

  $ caravan --shh forwarded.ml
  Verification successful.

A generator letting the queue's exception escape:

  $ caravan --shh escaping.ml
  [Error] File "escaping.ml", line 4, columns 38-51:
  4 | let to_gen q : _ gen = fun () -> Some (Queue.pop q)
                                            ^^^^^^^^^^^^^
  Type Error: This may raise Stdlib__Queue.Empty, which the contract of the function does not declare: add a raises clause.
  [1]

A client expecting the values in the wrong order:

  $ caravan --shh wrong_order.ml
  [Error] File "wrong_order.ml", line 20, columns 11-11:
  20 |   (a, b, c)
                  ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_order.ml", line 22, columns 12-40:
  22 |     ensures r === (Some 2, Some 1, None) *)
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]

A partial application captures its argument where it is bound, not at its call:

  $ caravan --shh wrong_sum.ml
  [Error] File "wrong_sum.ml", line 10, columns 7-7:
  10 |   add k
              ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_sum.ml", line 13, columns 12-25:
  13 |     ensures r = 2 * k + 2 *)
                   ^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
