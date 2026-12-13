(* Generators of one value. *)
type 'a gen = unit -> 'a option

(*@ invariant some (g : 'a gen) (x [@implicit] : 'a) *)
(*@ closure some (g : 'a Single.gen) (x : 'a) :
      r = g ()
      ensures r === Some x *)
