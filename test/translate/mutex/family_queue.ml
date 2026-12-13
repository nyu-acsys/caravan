type 'a t = { mutex : Mutex.t; cond : Condition.t; q : 'a Queue.t; mutable closed : bool }

let create () : _ t =
  {
    mutex = Mutex.create ();
    cond = Condition.create ();
    q = Queue.create ();
    closed = false;
  }
