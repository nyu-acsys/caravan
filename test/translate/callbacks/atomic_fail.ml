let apply (f : unit -> unit) (c : int Atomic.t) = f ()
(*@ atomic apply f c
    atomic requires own c n && n < max_int
    atomic ensures own c (n + 1)
    callback () = f ()
      atomic requires own c m && m < max_int
      atomic ensures own c (m + 1) *)

let client (c : int Atomic.t) = apply (fun () -> Atomic.set c 5) c
(*@ client c
    requires own c 0
    ensures own c 1 *)
