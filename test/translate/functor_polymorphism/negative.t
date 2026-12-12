A polymorphic actual operation must establish the requested module contract.

  $ ! caravan --shh wrong_contract.ml > rejected.out 2>&1
  $ grep 'Verification Error:' rejected.out
  Verification Error: The module argument does not establish this view's postcondition.
  $ ! grep -Eq 'Internal Error:|Unsupported Error:|timed out' rejected.out

A module argument may not raise what the requested contract does not declare.

  $ ! caravan --shh raising_undeclared.ml > raising.out 2>&1
  $ grep 'Type Error:' raising.out
  Type Error: The module operation may raise an exception this view does not declare.
  $ ! grep -Eq 'Internal Error:|Unsupported Error:' raising.out

Forwarding through a previously checked module rejects unsupported polymorphic operations.

  $ ! caravan --shh nested_specialization.ml > nested.out 2>&1
  $ grep 'Unsupported Error:' nested.out
  Unsupported Error: A polymorphic operation forwarded through a previously checked module view is not supported yet.
  $ ! grep -q 'Internal Error:' nested.out

Polymorphic checked views cannot yet be forwarded through another checked view.

  $ ! caravan --shh chained_unsupported.ml > chained.out 2>&1
  $ grep 'Unsupported Error:' chained.out
  Unsupported Error: A polymorphic operation forwarded through a previously checked module view is not supported yet.
  $ ! grep -q 'Internal Error:' chained.out
