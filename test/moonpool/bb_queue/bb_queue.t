Every function of the upstream queue verifies.

  $ caravan --shh bb_queue_.ml
  Verification successful.

A client forcing the sequence of to_seq and its tail, which the closure specification
stream describes, takes the queue's first two elements. Only the client is verified:

  $ mkdir client && cp bb_queue_.mlp client/ && cat bb_queue_.ml > client/bb_queue_.ml
  $ cat >> client/bb_queue_.ml <<'CLIENT'
  > 
  > let first_two self =
  >   match to_seq self () with
  >   | Seq.Nil -> None
  >   | Seq.Cons (x, tail) -> (
  >       match tail () with Seq.Nil -> None | Seq.Cons (y, _) -> Some (x, y))
  > (*@ result = first_two [a : 'a] [b : 'a] [rest : 'a list] self
  >     opens {Guard.is_mutex mutex; Guard.is_condition condition}
  >     requires (is_queue self mutex condition q share && Ghost.Mutex.context owner held &&
  >       not (Finset.mem mutex held) && state self (a :: b :: rest) closed)
  >     ensures (is_queue self mutex condition q share && result === Some (a, b) &&
  >       state self rest closed)
  >     raises Queue.Empty -> false *)
  > CLIENT
  $ caravan --shh --only first_two client/bb_queue_.ml
  Verification successful.
