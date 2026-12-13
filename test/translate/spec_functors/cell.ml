type t = { mutable value : int }

let make v = { value = v }
let set c v = c.value <- v

let client () =
  let c = make 0 in
  set c 5
