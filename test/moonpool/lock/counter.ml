(* A client of Lock_.Spec: a counter that its updates keep within a bound. *)
module Bounded = struct
  type elt = int
  type key = int
end

module L = Lock_.Spec (Bounded)

let count () =
  let l = L.create 0 in
  L.update l (fun x -> if x < 10 then x + 1 else x);
  L.set l 5;
  L.get l
