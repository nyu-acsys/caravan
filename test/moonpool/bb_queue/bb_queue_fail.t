Each variant changes the verified part of the upstream queue.

  $ sed '/^let rec to_seq/,$d' bb_queue_.ml > verified.ml

Closing without setting the flag breaks the queue's resource.

  $ mkdir unclosed && cp bb_queue_.mlp unclosed/
  $ sed 's/self.closed <- true;/self.closed <- false;/' verified.ml > unclosed/bb_queue_.ml
  $ caravan --shh unclosed/bb_queue_.ml > unclosed.out 2>&1
  [1]
  $ grep -m1 'Verification Error:' unclosed.out | sed 's/^.*Verification Error: /Verification Error: /'
  Verification Error: Failed to fold predicate. The body of the predicate may not hold at this point.

A size off by one is not the length at the atomic step.

  $ mkdir oversized && cp bb_queue_.mlp oversized/
  $ sed 's/let n = Queue.length self.q in/let n = Queue.length self.q + 1 in/' verified.ml > oversized/bb_queue_.ml
  $ caravan --shh oversized/bb_queue_.ml > oversized.out 2>&1
  [1]
  $ grep -m1 'Verification Error:' oversized.out | sed 's/^.*Verification Error: /Verification Error: /'
  Verification Error: The atomic specification may not have been committed before reaching this return point.

Passing an element to the callback twice breaks to_iter's invariant over the seen prefix.

  $ mkdir twice && cp bb_queue_.mlp twice/
  $ sed 's/^      k x$/      k x; k x/' verified.ml > twice/bb_queue_.ml
  $ caravan --shh twice/bb_queue_.ml > twice.out 2>&1
  [1]
  $ grep -m1 'Verification Error:' twice.out | sed 's/^.*Verification Error: /Verification Error: /'
  Verification Error: This loop invariant may not be maintained.
