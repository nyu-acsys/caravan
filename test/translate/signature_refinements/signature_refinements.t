A signature refined by type definitions or substitutions keeps its contracts, with the
refined types. A module declaring only module types is its own interface.

  $ caravan --shh refined.ml
  Verification successful.

  $ caravan --shh wrong_body.ml
  [Error] File "wrong_body.ml", line 3, columns 17-17:
  3 |   let clamp c = c
                       ^
  Verification Error: A postcondition may not hold at this return point.
  File "./ops_intf.ml", line 7, columns 31-42:
  7 |   (*@ result = clamp c ensures result >= 0 *)
                                     ^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
