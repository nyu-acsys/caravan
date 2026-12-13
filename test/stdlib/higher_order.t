Clients of List.map, List.fold_right, List.exists, List.for_all, Option.iter, Option.map
and Fun.protect choose their callbacks' invariants or pre- and postconditions.

  $ caravan --shh higher_order.ml
  Verification successful.

Lambdas that don't establish the chosen postconditions are reported at their returns, with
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
  [Error] File "higher_order_broken.ml", line 8, columns 71-71:
  8 | let reset (cell : int ref) = Fun.protect ~finally:(fun () -> cell := 1) (fun () -> !cell)
                                                                             ^
  Verification Error: A postcondition may not hold at this return point.
  File "higher_order_broken.mlp", line 10, columns 21-40:
  10 |     given finished = own cell.contents 0
                            ^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]
