(* A generator letting the queue's exception escape breaks its contract. *)
type 'a gen = unit -> 'a option

let to_gen q : _ gen = fun () -> Some (Queue.pop q)
(*@ r = to_gen q ()
    requires Queue.queue q values
    ensures match values with
      | [] -> r === None && Queue.queue q []
      | y :: rest -> r === Some y && Queue.queue q rest *)
