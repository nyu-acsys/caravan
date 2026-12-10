Every function of the upstream queue but to_gen and to_seq verifies against a logically
atomic specification. Caravan does not support functions returning closures yet, so
the complete file stops at to_gen.

  $ caravan --shh bb_queue_.ml 2>&1 | grep 'Unsupported Error:'
  Unsupported Error: The type 'a gen is not supported yet.
  $ mkdir prefix && sed '/^let to_gen/,$d' bb_queue_.ml > prefix/bb_queue_.ml
  $ cp bb_queue_.mlp prefix/
  $ caravan --shh prefix/bb_queue_.ml
  Verification successful.
