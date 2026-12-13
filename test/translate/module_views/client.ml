module Positive = struct
  type key = int
end

module P = Store.Spec (Positive)

let client () =
  let c = P.make 0 in
  P.set c 5
