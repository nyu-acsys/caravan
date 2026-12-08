type 'a t = { mutable value : 'a }

let make v = { value = v }
let set c v = c.value <- v

let client () =
  let c = make 0 in
  set c 5
