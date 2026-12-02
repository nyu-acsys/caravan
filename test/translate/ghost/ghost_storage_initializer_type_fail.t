Ghost initializers preserve the element type of reference values.

  $ caravan --shh ghost_storage_initializer_type_fail.ml
  [Error] File "ghost_storage_initializer_type_fail.ml", line 3, columns 63-68:
  3 |   let cell = Atomic.make 0 (*@ initializes [Ghost.init watched value] *) in
                                                                     ^^^^^
  Type Error: The value value has type bool ref but an expression was expected of type
    int ref
  Type bool is not compatible with type int.
  [1]
