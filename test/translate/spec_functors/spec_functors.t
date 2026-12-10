A spec functor in the .mlp proves the source's functions over the parameters of a
module type; a call goes through the one instance that proves the function.

  $ caravan --shh cell.ml
  Verification successful.

The types of a proof's parameters instantiate the type variables of the function it
proves.

  $ caravan --shh polymorphic.ml
  Verification successful.

An instance's predicates are those of its argument.

  $ caravan --shh cell_fail.ml
  [Error] File "cell_fail.mlp", line 26, columns 33-52:
  26 |   at (set c 0) (fun step -> fold Positive.inv 0 (-1); let r = step 0 in r)
                                        ^^^^^^^^^^^^^^^^^^^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  File "cell_fail.mlp", line 26, columns 33-52:
  26 |   at (set c 0) (fun step -> fold Positive.inv 0 (-1); let r = step 0 in r)
                                        ^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]

Only the proofs of a spec functor give parameters types.

  $ caravan --shh typed_parameter.ml
  [Error] File "typed_parameter.mlp", line 1, columns 6-38:
  1 | proof r = id (x : int) ensures (r = x) = ()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: Typed parameters (x : t) belong to the proofs of a spec functor's functions.
  [1]

With two instances proving a function, a call does not choose between them.

  $ caravan --shh two_instances.ml
  [Error] File "two_instances.ml", line 7, columns 10-14:
  7 |   let c = make 0 in
                ^^^^
  Unsupported Error: A call of make with several spec functor instances proving it is not supported yet.
  [1]

A spec functor's proof gives its result's type, and its resource names a library
predicate.

  $ caravan --shh queue.ml
  Verification successful.
