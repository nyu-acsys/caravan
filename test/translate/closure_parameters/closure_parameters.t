A functor's parameter can declare a closure specification: the functor's body calls
closures through the parameter's call clause, verified once, and an application passes a
library declaring a specification whose call clause establishes it, to which the client's
producers conform:

  $ caravan --shh clamp.ml
  Verification successful.

A body promising more than the call clause gives:

  $ caravan --shh wrong_body.ml
  [Error] File "wrong_body.ml", line 12, columns 70-70:
  12 |   let next (g : Bounded.gen) = match g () with None -> 0 | Some x -> x
                                                                             ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_body.ml", line 15, columns 24-33:
  15 |       ensures 0 <= r && r < n - 1 *)
                               ^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]

A producer that does not conform to the library's specification:

  $ caravan --shh wrong_producer.ml
  [Error] File "wrong_producer.ml", line 20, columns 8-8:
  20 | let half n () = if n > 0 then Some n else None
               ^
  Verification Error: A postcondition may not hold at this return point.
  File "./bounded.mli", line 8, columns 62-67:
  8 |       ensures match r with None -> true | Some x -> 0 <= x && x < n *)
                                                                    ^^^^^
  Related Location: This assertion may not hold.
  [1]

A parameter's call clause that the library's specification does not establish:

  $ caravan --shh stronger_parameter.ml
  [Error] File "stronger_parameter.ml", line 18, columns 32-32:
  18 | module Applied = Clamp (Bounded)
                                       ^
  Verification Error: The module argument does not establish this view's postcondition.
  File "stronger_parameter.ml", line 5, columns 2-2:
  5 |   (*@ closure below (g : Bounded.gen) (n : int) :
        ^
  Related Location: The requested module operation.
  File "./bounded.mli", line 6, columns 0-0:
  6 | (*@ closure below (g : Bounded.gen) (n : int) :
      ^
  Related Location: The actual module operation.
  [1]

An argument without the specification:

  $ caravan --shh local_argument.ml
  [Error] File "local_argument.ml", line 19, columns 17-30:
  19 | module Applied = Clamp (Local)
                        ^^^^^^^^^^^^^
  Type Error: This module argument declares no closure specification below, which its parameter's interface does.
  [1]

A specification of a polymorphic closure type in a module type:

  $ caravan --shh polymorphic_parameter.ml
  [Error] File "polymorphic_parameter.ml", line 5, columns 14-21:
  5 |   (*@ closure at_most (s : 'a Seq.t) (n : int) :
                    ^^^^^^^
  Unsupported Error: A closure specification in a module type whose closure is not of a monomorphic function type is not supported yet.
  [1]
