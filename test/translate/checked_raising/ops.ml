(* A view that may raise [Not_found]. *)
module type Ops = sig
  val first : int list -> int
  (*@ result = first xs
      ensures (match xs with [] -> false | y :: _ -> result = y)
      raises Not_found -> xs = [] *)
end
