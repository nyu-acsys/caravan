# Moonpool blocking queue

`bb_queue_.ml` is a byte-for-byte copy of Moonpool's
[`src/private/bb_queue_.ml`](https://github.com/c-cube/moonpool/blob/c51b63326602e75332b33a5e83b800c6a1476036/src/private/bb_queue_.ml)
at revision `c51b63326602e75332b33a5e83b800c6a1476036`.

A mutex protects the queue's `Queue.t` and its `closed` flag. The proof's predicate
`state self xs closed` holds the queue's abstract contents and flag; the mutex's
resource holds the other halves of the same ghost fields with the runtime fields.
`create` returns an empty, open queue; `close`, `push`, `pop`, `try_pop`, `try_push`,
`size` and `transfer` have logically atomic specifications over `state`:

- `pop` waits on the condition until the queue is non-empty or closed, and commits at
  the step that takes the first element, or raises `Closed` from a closed, empty queue.
- `try_pop` and `try_push` commit without a change when `try_lock` fails.
- `transfer` moves all elements to another `Queue.t` in one step, and returns them as
  its ghost result `moved`.

`to_iter` passes each element to a callback, with a given predicate `inv` over the
elements seen so far, until the queue is closed and empty.

`to_gen` and `to_seq` return closures without effects before them, so their contracts
are written for the full applications `to_gen self ()` and `to_seq self ()`: each pops
the first element, or returns `None` or `Seq.Nil` from a closed, empty queue. `to_gen`'s
contract is logically atomic: its step commits at `pop` on both outcomes, with `None`
when `pop` raises `Closed`. The tail of
`to_seq`'s `Seq.Cons` is a closure value, the partial application `to_seq self`, which
the closure specification `stream self tail` describes: calling it is a call of `to_seq`
again. The test's client takes the first two elements by forcing the sequence and its tail.
