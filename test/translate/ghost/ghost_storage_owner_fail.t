Ghost initializers preserve their field's OCaml owner type.

  $ caravan --shh ghost_storage_owner_fail.ml
  [Error] File "ghost_storage_owner_fail.ml", line 2, columns 47-50:
  2 |   let cell = ref 0 (*@ initializes [Ghost.init tag false] *) in
                                                     ^^^
  Type Error: This ghost field has a different owner type.
  [1]
