module Int_order = struct
  type t = int

  let compare (a : int) b = if a < b then -1 else if a > b then 1 else 0
end

module M = Ord.Sign (Int_order)

let pick () =
  let r = M.sign 1 2 in
  assert (r <= 0)
