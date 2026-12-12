An operation of a module checked against a signature may raise what the signature's
contract declares.

  $ caravan --shh raising.ml
  Verification successful.

An implementation raising where the view's contract does not allow it:

  $ caravan --shh wrong.ml
  [Error] File "wrong.mli", line 2, columns 0-0:
  Verification Error: The module argument does not establish this view's postcondition.
  File "./ops.ml", line 3, columns 2-29:
  3 |   val first : int list -> int
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: The requested module operation.
  File "wrong.ml", line 2, columns 2-58:
  2 |   let first = function [] -> raise Not_found | y :: _ -> y
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: The actual module operation.
  [1]

An implementation that never raises, behind a view that may:

  $ caravan --shh total.ml
  Verification successful.

An implementation that may raise, behind a view that declares no exceptions:

  $ caravan --shh hidden.ml
  [Error] File "hidden.mli", line 0, column -1 to line 2, column 0:
  Type Error: The module operation may raise an exception this view does not declare.
  File "hidden.ml", line 2, columns 2-58:
  2 |   let first = function [] -> raise Not_found | y :: _ -> y
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: The actual operation's contract.
  [1]
