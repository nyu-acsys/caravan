Finite snapshots are reusable and their contents retain their source types.

  $ caravan --shh sequences.ml
  Verification successful.
  $ caravan --shh --emit-rav sequences.ml > sequences.rav
  $ raven --shh sequences.rav
  Verification successful.

Traversal requires a snapshot capability, and construction preserves opaque identities.

  $ caravan --shh sequence_unowned.ml > unowned.out 2>&1
  [1]
  $ grep -c 'A precondition may not hold for this call' unowned.out
  1
  $ ! grep -qi 'timed out' unowned.out
  $ caravan --shh sequence_identity.ml > identity.out 2>&1
  [1]
  $ grep -c 'A postcondition may not hold' identity.out
  1
  $ ! grep -qi 'timed out' identity.out

Structural equality remains unsupported.

  $ caravan --shh sequence_equality.ml > equality.out 2>&1
  [1]
  $ grep -c 'Structural equality on values containing references is unsupported' equality.out
  1

Calling a sequence is a call through Seq.persistent's call clause, which needs that
predicate:

  $ caravan --shh sequence_force.ml > force.out 2>&1
  [1]
  $ grep -c 'A precondition may not hold for this call' force.out
  1
  $ caravan --shh sequence_second.ml
  Verification successful.

A program's own sequences that capture their values hold Seq.persistent for them, and
are checked against its call clause:

  $ caravan --shh sequence_produced.ml
  Verification successful.
  $ caravan --shh sequence_truncated.ml
  [Error] File "sequence_truncated.ml", line 1, columns 17-17:
  1 | let rec truncated l () =
                       ^
  Verification Error: A postcondition may not hold at this return point.
  File "caravan/stdlib/seq.mli", line 10, columns 14-27:
  Related Location: This assertion may not hold.
  File "caravan/stdlib/seq.mli", line 13, columns 24-29:
  Related Location: This assertion may not hold.
  File "caravan/stdlib/seq.mli", line 14, columns 35-42:
  Related Location: This assertion may not hold.
  File "caravan/stdlib/seq.mli", line 14, columns 46-70:
  Related Location: This predicate may not hold.
  [1]

So do sequences that lambdas produce:

  $ caravan --shh sequence_lambda.ml
  Verification successful.
