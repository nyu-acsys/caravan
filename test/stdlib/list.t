The bundled implementations are checked against their contracts, with their mathematical
models and algebra, each module as a program of its own. The library's copy of a model,
which clients use, is assumed.

  $ caravan --shh --check-stdlib
  Verification successful.
  $ caravan --shh --check-stdlib=List --emit-rav > list.rav
  $ raven --shh --fingerprints list.rav | tr -d '\r' > list.fingerprints
  $ grep -c 'reverse_involution' list.fingerprints
  1
  $ grep -cE '\.(length|rev_append|rev)_impl$|\.(iter|iteri|fold_left|fold_right|map|for_all|exists\^0)$' list.fingerprints
  10
  $ grep -cE '\.(to_seq_aux|to_seq|of_seq|caravan_conform_seq_persistent)$' list.fingerprints
  4
  $ ! grep -q 'caravan_stdlib_list_' list.fingerprints
  $ caravan --shh --check-stdlib=Option --emit-rav > option.rav
  $ raven --shh --fingerprints option.rav | tr -d '\r' > option.fingerprints
  $ grep -cE '\.(iter|map)$' option.fingerprints
  2
  $ caravan --shh --check-stdlib=Fun --emit-rav > fun.rav
  $ raven --shh --fingerprints fun.rav | tr -d '\r' > fun.fingerprints
  $ grep -cE '\.protect$' fun.fingerprints
  1

Only the bundled modules that have an implementation or a proof can be checked.

  $ caravan --shh --check-stdlib=Array
  [Error] The bundled standard library has no checked module Array; it has List, Option, Fun
  [1]

Clients use the checked algebra without checking the library's proofs again.
The mathematical model also applies outside OCaml's machine-integer domain.

  $ caravan --shh client.ml
  Verification successful.
  $ caravan --shh --emit-rav client.ml > client.rav
  $ raven --shh --fingerprints client.rav > client.fingerprints
  $ ! grep -q 'caravan_stdlib_list_' client.fingerprints

A source filename cannot make an ordinary user proof a trusted library proof.

  $ mkdir -p caravan/stdlib
  $ cp path_collision.ml caravan/stdlib/list.ml
  $ cp path_collision.mlp caravan/stdlib/list.mlp
  $ caravan --shh caravan/stdlib/list.ml > collision.out 2>&1
  [1]
  $ grep -c 'A postcondition may not hold' collision.out
  2
  $ ! grep -qi 'timed out' collision.out
  $ caravan --shh --emit-rav caravan/stdlib/list.ml > collision.rav
  $ raven --shh --fingerprints collision.rav > collision.fingerprints 2> collision-native.out
  [1]
  $ grep -c 'forged_' collision.fingerprints
  2
