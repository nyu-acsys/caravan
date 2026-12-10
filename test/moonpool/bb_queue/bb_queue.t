Every function of the upstream queue but to_seq verifies. Caravan does not support
closures stored in data yet, so the complete file stops at to_seq.

  $ caravan --shh bb_queue_.ml 2>&1 | grep 'Unsupported Error:'
  Unsupported Error: The type 'a Seq.node is not supported yet.
  $ mkdir prefix && sed '/^let rec to_seq/,$d' bb_queue_.ml > prefix/bb_queue_.ml
  $ cp bb_queue_.mlp prefix/
  $ caravan --shh prefix/bb_queue_.ml
  Verification successful.
