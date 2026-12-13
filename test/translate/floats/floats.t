Floats can be passed through and compared as logical values with [===].

  $ caravan --shh passed.ml
  Verification successful.

Their comparisons, where [nan] is unequal to itself, and their constants are not
modeled.

  $ caravan --shh compared.ml
  [Error] File "compared.ml", line 1, columns 35-40:
  1 | let same (a : float) (b : float) = a = b
                                         ^^^^^
  Unsupported Error: A comparison of floats is not supported yet.
  [1]

  $ caravan --shh ordered.ml
  [Error] File "ordered.ml", line 1, columns 41-46:
  1 | let smaller (a : float) (b : float) = if a < b then a else b
                                               ^^^^^
  Unsupported Error: A comparison of floats is not supported yet.
  [1]

  $ caravan --shh spec_equality.ml
  [Error] File "spec_equality.ml", line 2, columns 29-30:
  2 | (*@ r = identity a ensures r = a *)
                                   ^
  Unsupported Error: Structural equality on floats is not supported yet.
  [1]

  $ caravan --shh constant.ml
  [Error] File "constant.ml", line 1, columns 14-16:
  1 | let zero () = 0.
                    ^^
  Unsupported Error: This constant is not supported yet.
  [1]
