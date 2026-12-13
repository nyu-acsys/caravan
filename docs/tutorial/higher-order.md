# 3. Higher-order functions

A function that takes another function as an argument is verified once, against a
contract for the calls it makes to that argument. Its callers then show that what
they pass meets that contract. This chapter follows a **tally**: a reference that
counts the elements of a list, incremented by a function passed to an iterator.
The examples are in [`tally.ml`](../examples/tally.ml) and
[`tally.mlp`](../examples/tally.mlp), with exceptions and the standard library in
[`tally_stop.ml`](../examples/tally_stop.ml) and a bounded variant in
[`bounded_tally.ml`](../examples/bounded_tally.ml).

## Callback contracts {#sec:callback-contracts}

Start with an iterator over a list:

```caravan
<!--@include: ../examples/tally.ml{1,13}-->
```

The `callback` clause is the contract of the call `f x` in `iter`'s body: each such
call must establish its precondition, and may assume its postcondition afterwards.
Inside the clause, `x` is the call's argument and `()` its result, while `xs` and
`seen` take their values at that call.

`iter` cannot know what `f` does to the heap, so its contract is parametric in a
`given` predicate `inv`. Each caller chooses `inv`, and `iter` is verified once for
every choice. `inv seen remaining` describes the state after `f` has processed
the elements `seen`, with `remaining` still to come. The implicit parameter `seen`
defaults to `[]`, so callers start with `inv [] xs` and end with `inv xs []`.

`iter`'s proof supplies `seen` for the recursive call with `with { ... }` and
reassociates the lists with two library lemmas:

```proof
<!--@include: ../examples/tally.mlp{1,7}-->
```

## Choosing the invariant at the call {#sec:choosing-the-invariant-at-the-call}

A client counts the elements by passing a lambda that increments a reference:

```caravan
<!--@include: ../examples/tally.ml{15,21}-->
```

Its proof chooses `iter`'s invariant at the call:

```proof
<!--@include: ../examples/tally.mlp{9,13}-->
```

The choice may name the caller's variables, here `total` and `values`. Caravan
checks the call against `iter`'s contract with this `inv`, and verifies the lambda
against the callback clause with the same `inv`. In the lambda, `remaining` is not
empty, so the count stays below `max_int`, and the increment establishes the
invariant for the rest of the list.

## Proof steps inside a lambda {#sec:proof-steps-inside-a-lambda}

An invariant can describe the count through `seen` instead:

```proof
<!--@include: ../examples/tally.mlp{15,21}-->
```

The lambda must then show that `List.length (seen @ [x])` is one more than
`List.length seen`. `at (fun ...) on return` attaches a proof step to the lambda's
return, as `on return` does for a function. The step names the clause's `seen` and
`x`. Other steps can select accesses inside the lambda with `at (expression)`,
as in function outlines.

## Named functions and partial applications {#sec:named-functions-and-partial-applications}

The callback can also be a named function, or a partial application of one:

```caravan
<!--@include: ../examples/tally.ml{31,42}-->
```

`bump total` supplies the reference; the iterator passes each element. Its proof
chooses the same invariant as the lambda's:

```proof
<!--@include: ../examples/tally.mlp{23,27}-->
```

A named function is verified against its own contract, as any other function.
At the call, Caravan checks that `bump`'s contract, with `total` supplied, meets
the callback clause under the chosen invariant.

A function whose body is a function, as in `let adder n = fun x -> x + n`, takes the
parameters of both, and its contract is written for the full application:

```caravan
let adder n = fun x -> x + n
(*@ r = adder n x
    requires 0 <= n && n <= 100 && 0 <= x && x <= 100
    ensures r = x + n *)

let sums k =
  let add = adder (k + 1) in
  add 4 + add 5
(*@ r = sums k
    requires 0 <= k && k <= 10
    ensures r = 2 * k + 11 *)
```

A partial application bound by `let`, such as `add`, can be called later, or passed for
a callback; each call is checked against `adder`'s contract with the argument that
`add` captured where it was bound.

A partial application can also be stored in data, as the tail of a sequence is:

```caravan
let rec repeat x : _ Seq.t = fun () -> Seq.Cons (x, repeat x)
(*@ r = repeat x ()
    ensures match r with Seq.Nil -> false | Seq.Cons (y, _) -> y === x *)
```

A closure specification, declared in the proof file, describes what calling such a closure
does, here of a stream like the one below. It names the closure's other parameters, and its call clause is a contract for the call:

```proof
closure counting (n : int) (s : stream) :
  r = s ()
  ensures match r with
    | Nil -> n <= 0
    | Cons (x, rest) -> x = n && counting (n - 1) rest
```

`counting n s` is then a pure fact that contracts can state, as `count`'s does of the tail it
stores:

```caravan
type stream = unit -> node
and node = Nil | Cons of int * stream

let rec count n = fun () -> if n <= 0 then Nil else Cons (n, count (n - 1))
(*@ r = count n ()
    ensures match r with
      | Nil -> n <= 0
      | Cons (x, rest) -> x = n && counting (n - 1) rest *)
```

It holds of the closures whose producer, here `count (n - 1)`, captures the specification's
parameters. Caravan checks that each producer's contract gives the call clause.

A call of a closure found in data is checked against the call clause of the
specification for its type. Its other parameters are inferred from the facts that the
caller knows, as `n` is here from `counting 1 rest`:

```caravan
let second () =
  match count 2 () with
  | Nil -> 0
  | Cons (_, rest) -> ( match rest () with Nil -> 0 | Cons (y, _) -> y)
(*@ r = second ()
    ensures r = 1 *)
```

When several specifications describe the type, a step of the function's proof names the
one for the call, and can give its other parameters where inference does not find them:

```proof
proof second () =
  at (rest ()) by counting with { n = 1 }
```

An interface can declare a closure specification for its own predicate. The standard
library's `Seq.persistent sequence values` has the call clause that calling `sequence`
returns the first of `values` and a tail persistent for the rest, so a sequence from
`List.to_seq`, or one that a contract describes, can be called:

```caravan
let second (s : int Seq.t) =
  match s () with
  | Seq.Nil -> 0
  | Seq.Cons (_, rest) -> ( match rest () with Seq.Nil -> 0 | Seq.Cons (y, _) -> y)
(*@ r = second s
    requires Seq.persistent s [ 5; 7 ]
    ensures r = 7 *)
```

A program's own specifications come before its libraries' for the same type; a step
names a library's, as `by persistent`, when the program also declares one.

A program's own closure that a library's specification describes, by capturing its other
parameters, holds the specification for those values, and the program checks it against
the call clause. A recursive sequence capturing its list, as the standard library's
`List.to_seq` builds, holds `Seq.persistent` for the list, given a contract stating the
call clause:

```caravan
let rec counted l () =
  match l with [] -> Seq.Nil | x :: tail -> Seq.Cons (x, counted tail)
(*@ r = counted l ()
    ensures match l with
      | [] -> r === Seq.Nil
      | v :: rest ->
          (match r with
           | Seq.Nil -> false
           | Seq.Cons (x, tail) -> x === v && Seq.persistent tail rest) *)

let make l = counted l
(*@ result = make l
    ensures Seq.persistent result l *)
```

A lambda stored in data or returned is a producer too, capturing the variables it uses;
one capturing the specification's parameters conforms, as `fun () -> count m ()` does
with `let m = n - 1`. Its body is checked against the call clause.

A closure whose first stage creates state exposes it through the specification's
parameters, and its call clause says what a call does to it:

```caravan
type counter = unit -> int

let make () : counter =
  let r = ref 0 in
  fun () ->
    r := !r + 1;
    !r
```

```proof
closure count (r : int ref) (c : counter) :
  k = c () [n [@implicit] : int]
  requires own r.contents n && 0 <= n && n < 1000
  ensures own r.contents (n + 1) && k = n + 1

proof c, [r : int ref] = make ()
  ensures count r c && own r.contents 0 =
  on return Ghost.returns (fun c () -> r)
```

A call clause that requires a resource without giving it back describes a one-shot
closure: a second call lacks the resource.

A module type can declare a closure specification with its predicate, so that a
functor's parameter provides one. The functor's body calls closures through the
parameter's call clause and is verified once, against that clause alone. Here
`bounded.mli` declares the type `gen = unit -> int option`, the predicate `below` and
the same specification:

```caravan
module type BOUNDED = sig
  (*@ invariant below (g : Bounded.gen) (n [@implicit] : int) *)

  (*@ closure below (g : Bounded.gen) (n : int) :
        r = g ()
        ensures match r with None -> true | Some x -> 0 <= x && x < n *)
end

module Clamp (B : BOUNDED) = struct
  let next (g : Bounded.gen) = match g () with None -> 0 | Some x -> x
  (*@ r = next g [n [@implicit] : int]
      requires B.below g n && 0 < n
      ensures 0 <= r && r < n *)
end

module Applied = Clamp (Bounded)
```

An application passes a module whose specification has a call clause that gives the
parameter's, such as a library's. The client's producers conform to the library's
specification, as above. The closure's type may be polymorphic, such as `'a Seq.t`: the
functor's body is then verified for all types, and a partial application of a
polymorphic function at an instance, such as `const 3`, is a closure of the function's
own type.

The argument can also be a module of the program, outside a functor's body, declaring the
invariant and the specification as an interface does; the program's producers conform to
it as to a library's. Here `gen` is the program's own `unit -> int option`, and `BOUNDED`
names it in place of `Bounded.gen`. A producer establishes every specification of its
function type, the library's and the module's alike, so each must hold of it:

```caravan
module Local = struct
  (*@ invariant below (g : gen) (n [@implicit] : int) *)
  (*@ closure below (g : gen) (n : int) :
        r = g ()
        ensures match r with None -> true | Some x -> 0 <= x && x < n *)
end

module Applied = Clamp (Local)
```

## Passing a callback on {#sec:passing-a-callback-on}

A function can pass its own callback parameter to another higher-order function:

```caravan
<!--@include: ../examples/tally.ml{44,51}-->
```

`each`'s header has no list split of its own, so its clause declares `seen` and
`remaining` as implicit parameters of the callback: values that vary from one call
of `f` to the next. Its proof chooses `iter`'s invariant in terms of its own
`given` predicate `step`:

```proof
<!--@include: ../examples/tally.mlp{29,31}-->
```

With this choice, `iter`'s callback clause becomes `each`'s, so `f` meets it.
`each`'s clients choose `step` exactly as `iter`'s choose `inv`:

```proof
<!--@include: ../examples/tally.mlp{33,37}-->
```

## Exceptions and the standard library {#sec:exceptions-and-the-standard-library}

The bundled standard library gives `List.iter` the same contract, with an invariant
`inv seen remaining`:

```caravan
<!--@include: ../examples/tally_stop.ml{1,9}-->
```

```proof
<!--@include: ../examples/tally_stop.mlp{1,5}-->
```

A callback may raise an exception, which `List.iter` passes on. The `given`
predicate `abort e` describes the state when the callback raises `e`:

```caravan
<!--@include: ../examples/tally_stop.ml{11,18}-->
```

```proof
<!--@include: ../examples/tally_stop.mlp{7,14}-->
```

When the lambda raises `Negative`, it knows only the invariant, which therefore
also bounds the length of `remaining`. The handler then resumes with `abort
Negative`, whose count is within the list's length. The
[bundled contracts](./ocaml-subset#sec:libraries-and-dependency-discovery) list the predicates that each
library function takes.

## Pinning a callee's ghost values {#sec:pinning-a-callees-ghost-values}

A callback clause can name a ghost value that only the callee's precondition
determines. In this bounded tally, `update` applies `f` to a reference's value,
which stays between `0` and a bound `k`:

```caravan
<!--@include: ../examples/bounded_tally.ml{1,15}-->
```

```proof
<!--@include: ../examples/bounded_tally.mlp{1,10}-->
```

`k` is an implicit parameter of the predicate `bounded`, so `update` learns it from
the caller's resource `bounded r 10`. The lambda, though, is verified for every
call of `f`, and nothing in the clause alone says that `k` is `10`. The `given`
predicate `key` carries that information: the clause requires and returns
`key k`, and the caller chooses `key k = k = 10`. Choosing `key k = true` instead
fails, because the lambda's result `x + 1` cannot be shown to stay below an
arbitrary bound.

The same pattern pins the invariant of a lock or a functor parameter that a
callback works under.

Continue with [concurrent proofs](./concurrent-proofs).
