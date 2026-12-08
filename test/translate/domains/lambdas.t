Spawned lambdas whose bodies are not a call of a task are tasks of their own, whose
contracts the spawn's choices give; a spawned task without a facade gets one.

  $ caravan --shh lambdas.ml
  Verification successful.

A choice that the lambda does not establish fails at the lambda's return.

  $ sed 's/r = 16/r = 17/' lambdas.mlp > wrong_post.mlp
  $ cp lambdas.ml wrong_post.ml
  $ caravan --shh wrong_post.ml > wrong_post.out 2>&1
  [1]
  $ grep -A3 'Verification Error:' wrong_post.out
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_post.mlp", line 4, columns 42-48:
  4 |     given post r = own cell.contents 8 && r = 17
                                                ^^^^^^
  --
  Verification Error: A postcondition may not hold at this return point.
  File "wrong_post.ml", line 14, columns 32-43:
  14 | (*@ result = doubled () ensures result = 24 *)
                                       ^^^^^^^^^^^

Without an abort choice, the lambda may not raise.

  $ sed '/given abort/d' lambdas.mlp > no_abort.mlp
  $ cp lambdas.ml no_abort.ml
  $ caravan --shh no_abort.ml > no_abort.out 2>&1
  [1]
  $ grep -A3 'Error:' no_abort.out
  Type Error: This may raise Negative, which the spawn's choices do not allow: choose given abort e at the spawn.

A step that the lambda needs, removed, fails at its return.

  $ grep -v 'on return fold holds' lambdas.mlp > no_fold.mlp
  $ cp lambdas.ml no_fold.ml
  $ caravan --shh no_fold.ml 2>&1 | grep 'Error:'
  Verification Error: A postcondition may not hold at this return point.

Other given predicates are rejected.

  $ sed 's/given pre = own cell.contents 7/given inv = own cell.contents 7/' lambdas.mlp > other.mlp
  $ cp lambdas.ml other.ml
  $ caravan --shh other.ml 2>&1 | grep 'Error:'
  Type Error: Domain.spawn's given predicates are pre, post r and abort e, not inv.

Spawned lambdas in modules and functors.

  $ caravan --shh lambda_modules.ml
  Verification successful.

Spawned functions of another module need no facade either.

  $ caravan --shh qualified_spawn.ml
  Verification successful.

A task chosen at run time is not supported.

  $ caravan --shh dynamic_spawn.ml 2>&1 | grep 'Error:'
  Unsupported Error: A dynamically selected domain task is not supported yet.

A spawned function without a contract needs one, or choices at the spawn.

  $ caravan --shh uncontracted_spawn.ml 2>&1 | grep 'Error:'
  Type Error: The spawned function has no contract: give it one, or choose given pre and given post r at the spawn.

  $ caravan --shh uncontracted_chosen.ml
  Verification successful.
