Queue's contracts give its operations' effect on the queue's contents.

  $ caravan --shh queue.ml
  Verification successful.

Elements come out in the order they went in.

  $ sed 's/a = 1 && b = 2/a = 2 \&\& b = 1/' queue.ml > queue_order.ml
  $ caravan --shh queue_order.ml 2>&1 | grep 'Error:'
  Verification Error: This assertion may be violated.
