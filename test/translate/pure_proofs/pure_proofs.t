A pure function whose proof needs lemmas has its contract proved by its procedure, and
assumed by its function. A recursive one needs a variant, which its procedure checks.

  $ caravan --shh proved.ml
  Verification successful.

  $ caravan --shh --emit-rav proved.ml | grep -A6 -E "(func|proc) rev_onto" | grep -E "(func|proc) rev_onto|decreases"
    free func rev_onto(xs: List[Generic.A0.Carrier], ys: List[Generic.A0.Carrier])
      decreases xs
    proc rev_onto_impl(xs: List[Generic.A0.Carrier], ys: List[Generic.A0.Carrier])
      decreases xs

A proof outline is proof code as well.

  $ caravan --shh outlined.ml
  Verification successful.

Without a variant, the function of a recursive pure function with proof code would be
assumed without showing that it terminates.

  $ caravan --shh missing.ml
  [Error] File "missing.ml", line 1, columns 8-16:
  1 | let rec rev_onto (xs : 'a list) (ys : 'a list) =
              ^^^^^^^^
  Type Error: A recursive pure function with proof code needs a variant.
  [1]
