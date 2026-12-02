Ghost initializers require an allocation expression.

  $ caravan --shh ghost_storage_alias_fail.ml
  [Error] File "ghost_storage_alias_fail.ml", line 3, columns 19-60:
  3 |   let alias = cell (*@ initializes [Ghost.init tag false] *) in
                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: This annotation must follow a fresh allocation.
  [1]
