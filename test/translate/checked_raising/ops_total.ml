(* A view that may raise [Not_found], and returns anything for an empty list. *)
module type Ops = sig
  val first : int list -> int
  (*@ result = first xs
      ensures (match xs with [] -> true | y :: _ -> result = y)
      raises Not_found -> xs = [] *)
end
