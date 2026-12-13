A user-defined iteration verifies once against its callback contract, and clients
passing a lambda that captures a reference, a named function and a partial application
verify against the callers' choices.

  $ caravan --shh iter.ml
  Verification successful.

A function passes its callback on to another one: the closure for the inner call runs
the outer callback, and its choice names the outer function's given predicate.

  $ caravan --shh forward.ml
  Verification successful.

A lambda calls the outer function's callback, and its choice names the outer
function's given predicate, which the client's choice pins to a bound.

  $ caravan --shh forward_lambda.ml
  Verification successful.

A partial application's choice names a caller variable that the closure does not
capture, which travels in the closure's carried value.

  $ caravan --shh partial_choice.ml
  Verification successful.

A callback clause names the outer function's whole list through a defaulted
accumulator; the client's lambda bounds its count with a proof step.

  $ caravan --shh count.ml
  Verification successful.

Without type annotations, the given predicate's and the implicit parameter's types come
from the function's inferred type and its contract.

  $ caravan --shh unannotated.ml
  Verification successful.

A callback clause names an explicit parameter of the function, a value of its type,
which bounds the client's count.

  $ caravan --shh outer.ml
  Verification successful.

A clause may own a field of the function's parameter: a lambda that captures the variable
the client passes for it owns it, and one writing another reference does not.

  $ caravan --shh outer_own.ml
  Verification successful.
  $ caravan --shh outer_own_fail.ml
  [Error] File "outer_own_fail.ml", line 13, columns 21-27:
  13 |   apply c (fun () -> d := 1)
                            ^^^^^^
  Verification Error: A precondition may not hold for this call.
  Related Location: This own predicate may not hold
  [1]

Choices name the carried value, a single one or a pair, which the closures take as
a ghost argument; carried names without annotations have the carried value's types.

  $ caravan --shh carried.ml
  Verification successful.

Proof steps inside a lambda name the caller's ghost names, which the closure takes in
its carried value, and the caller's variables, which it captures.

  $ caravan --shh lambda_steps.ml
  Verification successful.

Inline annotations prove a higher-order function and its clients: proof steps in a
lambda's body, and choices written after the call.

  $ caravan --shh inline.ml
  Verification successful.

A call that creates closures needs a choice of each given predicate.

  $ caravan --shh missing_choices.ml
  [Error] File "missing_choices.ml", line 17, columns 2-44:
  17 |   iter (fun _ -> total := !total + 1) values;
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: This call needs a choice of inv, as given inv ... = t.
  [1]

A callback may raise the exceptions its clause declares, which the higher-order function
passes on; callers handle them or declare them, and a lambda raises no others.

  $ caravan --shh raises.ml
  Verification successful.
  $ caravan --shh raises_undeclared.ml
  [Error] File "raises_undeclared.ml", line 21, columns 2-57:
  21 |   iter (fun v -> if v < 0 then raise Stop else ()) values
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Type Error: This may raise Stop, which the contract of the function does not declare: add a raises clause.
  [1]
  $ caravan --shh raises_other.ml
  [Error] File "raises_other.ml", line 21, columns 31-46:
  21 |   iter (fun v -> if v < 0 then raise Not_found else ()) values
                                      ^^^^^^^^^^^^^^^
  Type Error: This may raise Not_found, which the contract of the function does not declare: add a raises clause.
  [1]

A given predicate about the exception, which the clauses pass on with raises e -> P,
is chosen by each client (a fact, or resources) or left out, which makes it false, as
an omitted raises clause: then the lambda raises nothing. A client whose contract
declares no exception proves from its choices and handlers that none escapes.

  $ caravan --shh abort.ml
  Verification successful.
  $ caravan --shh abort_escape.ml
  [Error] File "abort_escape.ml", line 23, columns 2-86:
  23 |   (try iter (fun v -> if v < 0 then raise Stop else last := v) values with Stop -> ());
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: This may raise an exception, which the contract of the function does not declare.
  [1]
  $ caravan --shh abort_default.ml
  [Error] File "abort_default.ml", line 23, columns 33-43:
  23 |     iter (fun v -> if v < 0 then raise Stop else ()) values;
                                        ^^^^^^^^^^
  Verification Error: A postcondition may not hold at this return point.
  File "abort_default.ml", line 23, columns 4-59:
  23 |     iter (fun v -> if v < 0 then raise Stop else ()) values;
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]

A raises clause with an existential over a predicate's argument translates, and Raven
reports that it computes no witness for it.

  $ caravan --shh abort_progress.ml
  [Error] File "abort_progress.ml", line 3, columns 38-41:
  3 | let apply (f : 'a -> unit) (x : 'a) = f x
                                            ^^^
  Verification Error: A postcondition may not hold at this return point.
  File "abort_progress.ml", line 9, columns 23-24:
  9 |     raises e -> exists s : 'a list. abort s e
                             ^
  Related Location: No witness could be computed for s, so the value of the instance held since line 3 was used.
  File "abort_progress.ml", line 9, columns 16-45:
  9 |     raises e -> exists s : 'a list. abort s e
                      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]

A lambda, or a partially applied function, that breaks the caller's choice is
rejected.

  $ caravan --shh broken_lambda.ml
  [Error] File "broken_lambda.ml", line 18, columns 36-36:
  18 |   apply_all (fun _ -> flag := false) xs;
                                           ^
  Verification Error: A postcondition may not hold at this return point.
  File "broken_lambda.mlp", line 3, columns 18-40:
  3 |     given inv u = own flag.contents true
                        ^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [Error] File "broken_lambda.ml", line 31, columns 27-27:
  31 |   apply_all (clear flag) xs;
                                  ^
  Verification Error: A postcondition may not hold at this return point.
  File "broken_lambda.ml", line 12, columns 18-19:
  12 |     callback () = f x
                         ^
  Related Location: Contract inherited from procedure Poly$apply_all$Callbacks.call_f.
  File "broken_lambda.ml", line 14, columns 14-20:
  14 |       ensures inv () *)
                     ^^^^^^
  Related Location: This application of inline predicate given_inv may not hold.
  File "broken_lambda.mlp", line 7, columns 18-40:
  7 |     given inv u = own flag.contents true
                        ^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This own predicate may not hold.
  [1]

A function-valued parameter without a callback clause is reported.

  $ caravan --shh missing_clause.ml
  [Error] File "missing_clause.ml", line 2, columns 11-12:
  2 | let twice (f : int -> int) (x : int) = f (f x)
                 ^
  Type Error: The function-valued parameter f needs a callback clause.
  [1]

An implicit parameter that the contract does not use is reported.

  $ caravan --shh implicit.ml
  [Warning] File "implicit.ml", line 3, columns 18-23:
  3 | (*@ r = first xs [extra [@implicit] : int]
                        ^^^^^
  Warning: The implicit parameter extra is not used by the contract.
  Verification successful.

A default needs [@implicit].

  $ caravan --shh explicit_default.ml
  [Error] File "explicit_default.ml", line 3, columns 18-41:
  3 | (*@ r = second xs [start : int list = []]
                        ^^^^^^^^^^^^^^^^^^^^^^^
  Syntax Error: A default for an explicit ghost parameter is not supported yet; mark it [@implicit].
  [1]

A callback clause names the type variables of its function's parameters, also where a
function before it shares its functor.

  $ caravan --shh generic_order.ml
  Verification successful.

Ghost code at a lambda's return follows the lambda, inline as (*@ proof e *) after it or
in an outline as at (fun ...) on return e. Without it, the lambda's postcondition fails.

  $ caravan --shh lambda_return.ml
  [Error] File "lambda_return.ml", line 21, columns 63-63:
  21 | let walk_unproved (values : int list) = List.iter (fun _ -> ()) values
                                                                      ^
  Verification Error: A postcondition may not hold at this return point.
  File "lambda_return.ml", line 22, columns 31-58:
  22 | (*@ given inv seen remaining = seen @ remaining === values *)
                                      ^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
  $ caravan --shh lambda_return_outline.ml
  Verification successful.
  $ caravan --shh lambda_return_anchor.ml
  [Error] File "lambda_return_anchor.mlp", line 2, columns 6-24:
  2 |   at (List.length values) on return ()
            ^^^^^^^^^^^^^^^^^^
  Type Error: On return at (code) anchors a lambda.
  [1]

A call that names an implicit argument names those before it too.

  $ caravan --shh named_implicit_partial.ml
  [Error] File "named_implicit_partial.ml", line 3, columns 69-78:
  3 | let rec walk (xs : int list) = match xs with [] -> () | _ :: rest -> walk rest
                                                                           ^^^^^^^^^
  Type Error: Name the implicit argument seen too, which precedes those this call names.
  [1]

A functor parameter's higher-order operation is the argument's own function, which
the module type's contract must state.

  $ caravan --shh functor_parameter.ml
  Verification successful.

  $ caravan --shh functor_parameter_choice.ml 2>&1 | grep 'Error:'
  Verification Error: A postcondition may not hold at this return point.
  Verification Error: A postcondition may not hold at this return point.

  $ caravan --shh functor_parameter_mismatch.ml 2>&1 | grep 'Error:'
  Unsupported Error: A higher-order operation of a functor argument whose contract differs from the parameter's is not supported yet.

  $ caravan --shh functor_parameter_unapplied.ml 2>&1 | grep 'Error:'
  Unsupported Error: An unapplied functor whose body uses its parameter outside a generic translation is not supported yet.

An atomic callback runs at the step where its caller commits; the outer values its
clause names are fixed for the call, and its update binds only its own.

  $ caravan --shh atomic.ml
  Verification successful.

  $ caravan --shh atomic_fail.ml 2>&1 | grep 'Error:'
  Verification Error: The atomic postcondition may not hold after this step, which linearizes the function.
  Verification Error: A postcondition may not hold at this return point.
  Verification Error: An atomic postcondition may not hold at this commit point.
  Verification Error: A postcondition may not hold at this return point.

A callback takes a callback: its closure module has a functor member over the closure
module of the nested callback's arguments, which the client implements by applying the
worker of the passed function, named or lambda, to an adapter.

  $ caravan --shh nested.ml
  Verification successful.

The passed functions call their callback with values that the nested clause does not
admit.

  $ caravan --shh nested_fail.ml
  [Warning] File "nested_fail.ml", line 4, columns 0-65:
  4 | let run (h : (int -> unit) -> unit) = h (fun x -> assert (x > 0))
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Warning: run is trusted: its contract is assumed, not verified.
  [Error] File "nested_fail.ml", line 16, columns 15-24:
  16 | let named () = run twice
                      ^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_fail.ml", line 8, columns 17-22:
  8 |         requires x > 0
                       ^^^^^
  Related Location: This assertion may not hold.
  [Error] File "nested_fail.ml", line 19, columns 52-55:
  19 | let lambda (n : int) = run (fun g -> if n >= 0 then g n)
                                                           ^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_fail.ml", line 8, columns 17-22:
  8 |         requires x > 0
                       ^^^^^
  Related Location: This assertion may not hold.
  [1]

Callbacks nest more than one level deep: a functor member's adapter has functor members
of its own, with adapters the other way.

  $ caravan --shh nested_deep.ml
  Verification successful.

  $ caravan --shh nested_deep_fail.ml
  [Warning] File "nested_deep_fail.ml", line 5, columns 0-64:
  5 | let run (h : ((int -> unit) -> unit) -> unit) = h (fun k -> k 1)
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Warning: run is trusted: its contract is assumed, not verified.
  [Warning] File "nested_deep_fail.ml", line 41, column 0 to line 42, column 42:
  41 | let run3 (h : (((int -> unit) -> unit) -> unit) -> unit) =
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Warning: run3 is trusted: its contract is assumed, not verified.
  [Error] File "nested_deep_fail.ml", line 15, columns 63-66:
  15 | let worker (h : ((int -> unit) -> unit) -> unit) = h (fun k -> k 0)
                                                                      ^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_deep_fail.ml", line 20, columns 19-24:
  20 |           requires x > 0
                          ^^^^^
  Related Location: This assertion may not hold.
  [Error] File "nested_deep_fail.ml", line 24, columns 49-56:
  24 | let lambda () = run (fun m -> m (fun x -> assert (x > 1)))
                                                        ^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "nested_deep_fail.ml", line 38, columns 18-28:
  38 | let stronger () = run middle
                         ^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_deep_fail.ml", line 35, columns 17-22:
  35 |         requires x > 1
                        ^^^^^
  Related Location: This assertion may not hold.
  [Error] File "nested_deep_fail.ml", line 54, columns 42-45:
  54 | let three () = run3 (fun p -> p (fun k -> k 0))
                                                 ^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_deep_fail.ml", line 48, columns 21-26:
  48 |             requires x > 0
                            ^^^^^
  Related Location: This assertion may not hold.
  [1]

A nested clause, at any depth, names a parameter of the enclosing function, and a
clause an implicit parameter without a default: each closure relates the value to its
environment, which the callback's procedure requires of the value it is passed. A
closure whose lambda does not capture the value under its name does not constrain it.

  $ caravan --shh nested_outer.ml
  Verification successful.

  $ caravan --shh nested_outer_fail.ml
  [Warning] File "nested_outer_fail.ml", line 7, column 0 to line 8, column 36:
  7 | let check_all (bound : int) (iter : (int -> unit) -> unit) =
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Warning: check_all is trusted: its contract is assumed, not verified.
  [Error] File "nested_outer_fail.ml", line 21, columns 6-9:
  21 |       k 3)
             ^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_outer_fail.ml", line 14, columns 17-26:
  14 |         requires x < bound
                        ^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "nested_outer_fail.ml", line 25, columns 24-39:
  25 |   iter (fun x -> assert (x < bound - 1))
                               ^^^^^^^^^^^^^^^
  Verification Error: This assertion may be violated.
  [Error] File "nested_outer_fail.ml", line 33, columns 2-36:
  33 |   iter (fun x -> assert (x < bound))
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_outer_fail.ml", line 36, columns 18-22:
  36 |     callback () = iter k begin
                         ^^^^
  Related Location: Procedure call_iter inherited from procedure Poly$unestablished$Callbacks.H_Signature_iter.call_iter.
  File "nested_outer_fail.ml", line 37, columns 15-24:
  37 |       requires bound > 2
                      ^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "nested_outer_fail.ml", line 50, columns 22-46:
  50 | let named_client () = check_all 10 above_three
                             ^^^^^^^^^^^^^^^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_outer_fail.ml", line 46, columns 13-22:
  46 |     requires bound > 3
                    ^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "nested_outer_fail.ml", line 53, columns 80-83:
  53 | let unchecked (bound : int) (h : ((int -> unit) -> unit) -> unit) = h (fun k -> k 1)
                                                                                       ^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_outer_fail.ml", line 58, columns 19-28:
  58 |           requires x < bound
                          ^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]

  $ caravan --shh nested_outer_capture.ml
  [Error] File "nested_outer_capture.ml", line 6, columns 24-31:
  6 |   iter (fun x -> assert (x < b))
                              ^^^^^^^
  Verification Error: This assertion may be violated.
  [1]

  $ caravan --shh nested_outer_deep.ml
  Verification successful.

A generic function's nested callbacks: the interface of their arguments' closure modules
is a member of the function's, and uses its value dictionaries.

  $ caravan --shh nested_generic.ml
  Verification successful.

  $ caravan --shh nested_generic_fail.ml
  [Warning] File "nested_generic_fail.ml", line 4, column 0 to line 5, column 62:
  4 | let check_all (n : int) (v : 'a) (iter : ('a list -> unit) -> unit) =
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  Warning: check_all is trusted: its contract is assumed, not verified.
  [Error] File "nested_generic_fail.ml", line 14, columns 39-49:
  14 | let wrong () = check_all 1 3 (fun k -> k [ 3; 4 ])
                                              ^^^^^^^^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_generic_fail.ml", line 10, columns 17-36:
  10 |         requires List.length xs <= n
                        ^^^^^^^^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [Error] File "nested_generic_fail.ml", line 18, columns 14-17:
  18 |   h (fun k -> k v)
                     ^^^
  Verification Error: A precondition may not hold for this call.
  File "nested_generic_fail.ml", line 23, columns 19-28:
  23 |           requires 1 < bound
                          ^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
