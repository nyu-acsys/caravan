The tutorial contracts and both proof modes are checked with their companions.

  $ caravan --shh contracts.ml
  Verification successful.

  $ caravan --shh automatic_cell.ml
  Verification successful.

  $ caravan --shh manual_cell.ml
  Verification successful.

  $ caravan --shh proof_syntax.ml
  Verification successful.

  $ caravan --shh ghost_scopes.ml
  Verification successful.

The higher-order chapter's tally, with exceptions and the standard library, and its
bounded variant.

  $ caravan --shh tally.ml
  Verification successful.

  $ caravan --shh tally_stop.ml
  Verification successful.

  $ caravan --shh bounded_tally.ml
  Verification successful.
