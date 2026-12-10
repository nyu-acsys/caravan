(* A closure specification of a polymorphic type in a module type. *)
module type SOURCE = sig
  (*@ invariant at_most (s : 'a Seq.t) (n [@implicit] : int) *)

  (*@ closure at_most (s : 'a Seq.t) (n : int) :
        r = s ()
        ensures match r with Seq.Nil -> true | Seq.Cons (_, t) -> 0 < n && at_most t (n - 1) *)

end
