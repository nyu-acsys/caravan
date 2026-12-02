An allocation inside an argument does not make the enclosing call fresh.

  $ caravan --shh ghost_storage_call_fail.ml
  [Error] File "ghost_storage_call_fail.ml", line 4, columns 30-71:
  4 |   let cell = identity (ref 0) (*@ initializes [Ghost.init tag false] *) in
                                    ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: This annotation must follow a fresh allocation.
  [1]
