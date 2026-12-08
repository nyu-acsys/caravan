The upstream lock verifies against its spec functor, and a client of it verifies a
bounded update with a callback.

  $ caravan --shh lock_.ml
  Verification successful.
  $ caravan --shh counter.ml
  Verification successful.
