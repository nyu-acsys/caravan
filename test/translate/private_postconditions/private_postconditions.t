An atomic function's ordinary postconditions are private: they see its implicit
parameters as they were when it linearized, and its results computed afterwards.
Its outcome is private too if no atomic raises clause decides it, so it may raise
after it linearizes.

  $ caravan --shh private_stack.ml
  Verification successful.

Private postconditions that do not hold are rejected.

  $ caravan --shh private_stack_fail.ml
  [Error] File "private_stack_fail.ml", line 12, columns 40-40:
  12 | let to_list t = List.rev @@ Atomic.get t
                                               ^
  Verification Error: A postcondition may not hold at this return point.
  File "private_stack_fail.mli", line 23, columns 12-20:
  23 |     ensures r === xs *)
                   ^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "private_stack_fail.ml", line 13, columns 48-48:
  13 | let pop_all t = Atomic.exchange t [] |> List.rev
                                                       ^
  Verification Error: A postcondition may not hold at this return point.
  File "private_stack_fail.mli", line 29, columns 12-20:
  29 |     ensures r === xs *)
                   ^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "private_stack_fail.ml", line 18, columns 12-34:
  18 | let top t = top_opt t |> of_option
                   ^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A postcondition may not hold at this return point.
  File "private_stack_fail.mli", line 41, columns 20-28:
  41 |     raises Empty -> xs <> [] *)
                           ^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
