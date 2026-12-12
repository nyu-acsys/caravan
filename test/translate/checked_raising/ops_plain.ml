(* A view that does not raise. *)
module type Ops = sig
  val first : int list -> int
  (*@ result = first xs
      requires (xs <> [])
      ensures (match xs with [] -> false | y :: _ -> result = y) *)
end
