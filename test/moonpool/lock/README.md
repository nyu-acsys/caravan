# Moonpool lock

`lock_.ml` is a byte-for-byte copy of Moonpool's
[`src/private/lock_.ml`](https://github.com/c-cube/moonpool/blob/c51b63326602e75332b33a5e83b800c6a1476036/src/private/lock_.ml)
at revision `c51b63326602e75332b33a5e83b800c6a1476036`.

The proof's spec functor `Spec` takes the lock's invariant, `inv k x`, over a key `k`
that `create` chooses and a ghost field records. `with_`, `update` and `update_map`
run their callbacks with the invariant held. A given predicate `key` tells the
callbacks which key they work on, and a client pins it at its call.

`counter.ml` is a client of the proof: it applies `Lock_.Spec` to a bounded counter
and updates it with a callback that keeps the bound.
