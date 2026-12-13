Contracts after a use of a module type, in an include or a module declaration, are for the
values of the refined signature, named by their headers: each use can give its own
contracts for its own arguments.

  $ caravan --shh cell.ml
  Verification successful.

  $ caravan --shh arith.ml
  Verification successful.

Clients call the operations with these contracts.

  $ mkdir client && cp arith.mli arith_intf.ml client.ml client/
  $ caravan --shh client/client.ml
  Verification successful.

An implementation that does not establish a contract:

  $ caravan --shh arith_wrong.ml
  [Error] File "arith_wrong.ml", line 2, columns 46-46:
  2 |   let pick ~first a b = if first then b else a
                                                    ^
  Verification Error: A postcondition may not hold at this return point.
  File "arith_wrong.mli", line 2, columns 45-50:
  2 | (*@ r = pick first a b ensures if first then r = a else r = b *)
                                                   ^^^^^
  Related Location: This assertion may not hold.
  File "arith_wrong.mli", line 2, columns 56-61:
  2 | (*@ r = pick first a b ensures if first then r = a else r = b *)
                                                              ^^^^^
  Related Location: This assertion may not hold.
  [1]

A contract for a value the signature does not have:

  $ caravan --shh arith_unknown.ml
  [Error] File "arith_unknown.mli", line 5, columns 0-35:
  5 | (*@ r = choose a b ensures r = a *)
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: The signature has no value choose.
  [1]

A contract for a value whose module type already gives it one:

  $ caravan --shh arith_twice.ml
  [Error] File "arith_twice.mli", line 2, columns 0-64:
  2 | (*@ r = pick first a b ensures if first then r = a else r = b *)
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: The value pick already has a contract.
  [1]
