A library function's type variable that only its contract names takes its type at each
call from the call's choices: from a parameter's annotation, or from a choice's body.

  $ caravan --shh transactions.ml
  Verification successful.

A call whose choices determine no such type is rejected.

  $ caravan --shh transactions_untyped.ml
  [Error] File "transactions_untyped.ml", line 2, columns 17-52:
  2 | let nothing () = Txn.commit { tx = (fun ~xt -> ()) }
                       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: This call needs the type that 'b stands for: no choice's parameter has it, by an annotation, as given p (x : t) = ..., or by the choice's body.
  [1]
