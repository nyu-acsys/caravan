Quantifiers in an interface may range over its type variables, and a function may be
named exists. A [@ghost] binder ranges over all values of its logical type, not only
those of the OCaml type.

  $ caravan --shh ghost_binders.ml
  Verification successful.

Without [@ghost], the binder ranges over OCaml ints only.

  $ caravan --shh ghost_binders_fail.ml
  [Error] File "ghost_binders_fail.ml", line 3, columns 24-24:
  3 | let beyond (x : int) = x
                              ^
  Verification Error: A postcondition may not hold at this return point.
  File "ghost_binders_fail.mli", line 12, columns 12-55:
  12 |     ensures exists n : int. n = 4611686018427387903 + 1 *)
                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
