(* No choice says what the transaction's locations hold. *)
let nothing () = Txn.commit { tx = (fun ~xt -> ()) }
(*@ given footprint ls = true
    given post before after r = true *)
