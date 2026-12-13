(* Generators of naturals below a bound. *)
type gen = unit -> int option

(*@ invariant below (g : gen) (n [@implicit] : int) *)

(*@ closure below (g : Bounded.gen) (n : int) :
      r = g ()
      ensures match r with None -> true | Some x -> 0 <= x && x < n *)
