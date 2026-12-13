A module with spec functors and no interface is a library to its clients: its types
are abstract and its spec functors are trusted, their contracts their proofs' headers.

  $ caravan --shh store.ml
  Verification successful.

  $ caravan --shh client.ml
  Verification successful.

  $ caravan --shh client_fail.ml
  [Error] File "client_fail.mlp", line 7, columns 35-51:
  7 |   at (P.set c 5) (fun step -> fold Positive.inv 6 5; let r = step 0 in r)
                                         ^^^^^^^^^^^^^^^^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  File "client_fail.mlp", line 7, columns 35-51:
  7 |   at (P.set c 5) (fun step -> fold Positive.inv 6 5; let r = step 0 in r)
                                         ^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
