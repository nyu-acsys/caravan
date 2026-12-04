Clients of List.map, List.fold_right, List.exists, List.for_all, Option.iter and Option.map choose their callbacks'
invariants or pre- and postconditions.

  $ caravan --shh higher_order.ml
  Verification successful.

A lambda that doesn't establish the chosen postcondition is reported at its return, with
the choice.

  $ caravan --shh higher_order_broken.ml
  [Error] File "higher_order_broken.ml", line 1, columns 71-71:
  1 | let triple (value : int option) = Option.map (fun amount -> amount * 2) value
                                                                             ^
  Verification Error: A postcondition may not hold at this return point.
  File "higher_order_broken.mlp", line 4, columns 31-50:
  4 |     given post amount result = result = amount * 3
                                     ^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
