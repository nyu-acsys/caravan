type t = { mutable value : int }

let make v = { value = v }
let set c v = c.value <- v
