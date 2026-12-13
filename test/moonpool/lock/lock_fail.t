A lock created without its invariant cannot hold its resource.

  $ sed 's/Ghost.Mutex.context owner held && I.inv k content/Ghost.Mutex.context owner held/' lock_.mlp > lock_.mlp.new
  $ mkdir no_invariant && cp lock_.ml no_invariant/ && mv lock_.mlp.new no_invariant/lock_.mlp
  $ caravan --shh no_invariant/lock_.ml > no_invariant.out 2>&1
  [1]
  $ grep -m1 'Verification Error:' no_invariant.out | sed 's/^.*Verification Error: /Verification Error: /'
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.

A client's callback must keep the invariant at the key it pins.

  $ mkdir unbounded && cp lock_.ml lock_.mlp unbounded/
  $ sed 's/if x < 10 then x + 1 else x/x + 1/' counter.ml > unbounded/counter.ml
  $ sed 's/if x < 10 then x + 1 else x/x + 1/' counter.mlp > unbounded/counter.mlp
  $ caravan --shh unbounded/counter.ml > unbounded.out 2>&1
  [1]
  $ grep -m1 'Verification Error:' unbounded.out | sed 's/^.*Verification Error: /Verification Error: /'
  Verification Error: A postcondition may not hold at this return point.

A client cannot pin a key other than the lock's.

  $ mkdir wrong_key && cp lock_.ml lock_.mlp counter.ml wrong_key/
  $ sed 's/given key k = k = 10/given key k = k = 11/' counter.mlp > wrong_key/counter.mlp
  $ caravan --shh wrong_key/counter.ml > wrong_key.out 2>&1
  [1]
  $ grep -m1 'Verification Error:' wrong_key.out | sed 's/^.*Verification Error: /Verification Error: /'
  Verification Error: A precondition may not hold for this call.
