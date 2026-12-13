A functor of a library interface is a trusted stub of its client: its contracts are
assumed, over the client's argument, and its predicates are abstract.

  $ caravan --shh cell_client.ml
  Verification successful.

  $ caravan --shh cell_client_fail.ml
  [Error] File "cell_client_fail.mlp", line 7, columns 35-51:
  7 |   at (P.set c 5) (fun step -> fold Positive.inv 6 5; let r = step 0 in r)
                                         ^^^^^^^^^^^^^^^^
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.
  File "cell_client_fail.mlp", line 7, columns 35-51:
  7 |   at (P.set c 5) (fun step -> fold Positive.inv 6 5; let r = step 0 in r)
                                         ^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]

  $ caravan --shh sign_client.ml
  Verification successful.

  $ caravan --shh sign_client_fail.ml
  [Error] File "sign_client_fail.ml", line 11, columns 9-17:
  11 |   assert (r <= 0)
                ^^^^^^^^
  Verification Error: This assertion may be violated.
  [1]

The functor's contracts type at their place in the interface.

  $ caravan --shh broken_client.ml
  [Error] File "./broken.mli", line 10, columns 18-22:
  10 |       ensures r = true *)
                         ^^^^
  Type Error: This specification has type bool, but int is required.
  [1]
