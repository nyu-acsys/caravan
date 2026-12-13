Partial applications stored in data are closure values: a monomorphic stream, a
polymorphic one, and the standard library's sequences:

  $ caravan --shh count.ml
  Verification successful.
  $ caravan --shh repeat.ml
  Verification successful.
  $ caravan --shh sequence.ml
  Verification successful.

A client expecting the wrong first element:

  $ caravan --shh wrong_first.ml
  [Error] File "wrong_first.ml", line 6, columns 73-73:
  6 | let first () = match repeat 3 () with Seq.Nil -> 0 | Seq.Cons (y, _) -> y
                                                                               ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_first.ml", line 8, columns 12-17:
  8 |     ensures r = 4 *)
                  ^^^^^
  Related Location: This assertion may not hold.
  [1]

Calling a closure value found in data, which no closure specification of the program
describes, through Seq.persistent's, which it is not known to satisfy:

  $ caravan --shh call.ml
  [Error] File "call.ml", line 9, columns 34-41:
  9 |   | Seq.Cons (_, rest) -> ( match rest () with Seq.Nil -> 0 | Seq.Cons (y, _) -> y)
                                        ^^^^^^^
  Verification Error: A precondition may not hold for this call.
  File "caravan/stdlib/seq.mli", line 7, columns 12-22:
  Related Location: This predicate may not hold.
  [1]

A producer less polymorphic than the sequence storing it:

  $ caravan --shh instance.ml
  [Error] File "instance.ml", line 3, columns 52-65:
  3 |  fun () -> if n <= 0 then Seq.Nil else Seq.Cons (n, count (n - 1))
                                                          ^^^^^^^^^^^^^
  Unsupported Error: A closure value whose producer is less polymorphic than the type storing it is not supported yet.
  [1]

A program that also uses the standard library's finite sequences:

  $ caravan --shh finite.ml
  Verification successful.

A closure specification, which the producers of its closures satisfy:

  $ caravan --shh counting.ml
  Verification successful.

A call clause that a producer does not satisfy:

  $ caravan --shh wrong_counting.ml
  [Error] File "wrong_counting.mlp", line 5, columns 54-54:
  5 |     | Cons (x, rest) -> x = n && counting (n - 1) rest
                                                            ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_counting.mlp", line 4, columns 13-18:
  4 |     | Nil -> n < 0
                   ^^^^^
  Related Location: This assertion may not hold.
  [1]

Two closure specifications for the closure type of a call:

  $ caravan --shh ambiguous.ml
  [Error] File "ambiguous.ml", line 14, columns 30-37:
  14 |   | Cons (_, rest) -> ( match rest () with Nil -> 0 | Cons (y, _) -> y)
                                     ^^^^^^^
  Unsupported Error: A call of a closure value that no single closure specification describes is not supported yet.
  [1]

A call naming one of them, and the argument of its other parameter:

  $ caravan --shh named.ml
  Verification successful.

A name that is not a closure specification for the call:

  $ caravan --shh misnamed.ml
  [Error] File "misnamed.mlp", line 11, columns 18-25:
  11 |   at (rest ()) by countin
                         ^^^^^^^
  Type Error: No closure specification countin describes this call.
  [1]

A closure specification named at a call of a function:

  $ caravan --shh misplaced.ml
  [Error] File "misplaced.mlp", line 11, columns 21-29:
  11 |   at (count 2 ()) by counting
                            ^^^^^^^^
  Type Error: A closure specification can be named only at a call of a closure value.
  [1]

A lambda is a producer too, capturing the variables it uses; one capturing the
specification's parameters conforms:

  $ caravan --shh lambda.ml
  Verification successful.
  $ caravan --shh wrong_lambda.ml
  [Error] File "wrong_lambda.mlp", line 5, columns 54-54:
  5 |     | Cons (x, rest) -> x = n && counting (n - 1) rest
                                                            ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_lambda.mlp", line 4, columns 13-19:
  4 |     | Nil -> n <= 0
                   ^^^^^^
  Related Location: This assertion may not hold.
  File "wrong_lambda.mlp", line 5, columns 24-29:
  5 |     | Cons (x, rest) -> x = n && counting (n - 1) rest
                              ^^^^^
  Related Location: This assertion may not hold.
  [1]

A closure whose first stage creates state, exposed through the specification's
parameters:

  $ caravan --shh counter.ml
  Verification successful.
  $ caravan --shh wrong_counter.ml
  [Error] File "wrong_counter.mlp", line 4, columns 45-45:
  4 |   ensures own r.contents (n + 1) && k = n + 1
                                                   ^
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_counter.mlp", line 4, columns 10-32:
  4 |   ensures own r.contents (n + 1) && k = n + 1
                ^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]

A one-shot closure, whose call clause consumes a resource:

  $ caravan --shh once.ml
  Verification successful.
  $ caravan --shh twice.ml
  [Error] File "twice.ml", line 14, columns 10-14:
  14 |   let b = t () in
                 ^^^^
  Verification Error: A precondition may not hold for this call.
  File "twice.ml", line 14, columns 10-14:
  14 |   let b = t () in
                 ^^^^
  Related Location: No witness could be computed for $bind_r&2, so the value of the instance held since line 12 was used.
  File "twice.mlp", line 3, columns 11-27:
  3 |   requires own r.contents v
                 ^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]

A lambda capturing a local function:

  $ caravan --shh local_function.ml
  [Error] File "local_function.ml", line 6, columns 2-18:
  6 |   fun () -> step 0
        ^^^^^^^^^^^^^^^^
  Unsupported Error: A closure value from a lambda using a local function is not supported yet.
  [1]
