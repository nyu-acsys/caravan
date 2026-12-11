A functor's argument can be a module of the program declaring an abstract invariant and a
closure specification, as a library's interface does: the program's producers establish
it:

  $ caravan --shh clamp.ml
  Verification successful.

A producer not establishing the module's specification:

  $ caravan --shh wrong_producer.ml
  [Error] File "wrong_producer.ml", line 29, columns 8-8:
  29 | let half n () = Some n
               ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_producer.ml", line 23, columns 54-60:
  23 |         ensures match r with None -> true | Some x -> 0 <= x && x < n *)
                                                             ^^^^^^
  Related Location: This assertion may not hold.
  File "wrong_producer.ml", line 23, columns 64-69:
  23 |         ensures match r with None -> true | Some x -> 0 <= x && x < n *)
                                                                       ^^^^^
  Related Location: This assertion may not hold.
  [1]

A module whose specification's call clause does not give the parameter's:

  $ caravan --shh weaker_argument.ml
  [Error] File "weaker_argument.ml", line 27, columns 30-30:
  27 | module Applied = Clamp (Local)
                                     ^
  Verification Error: The module argument does not establish this view's postcondition.
  File "weaker_argument.ml", line 6, columns 2-2:
  6 |   (*@ closure below (g : gen) (n : int) :
        ^
  Related Location: The requested module operation.
  File "weaker_argument.ml", line 21, columns 2-2:
  21 |   (*@ closure below (g : gen) (n : int) :
         ^
  Related Location: The actual module operation.
  [1]

A nested module declaring the specification:

  $ caravan --shh nested.ml
  Verification successful.

A specification in a functor's body:

  $ caravan --shh functor_body.ml
  [Error] File "functor_body.ml", line 21, column 2 to line 23, column 72:
  21 |   (*@ closure below (g : gen) (n : int) :
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Unsupported Error: A closure specification in a functor's body is not supported yet.
  [1]
