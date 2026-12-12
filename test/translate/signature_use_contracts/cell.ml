type t = int Atomic.t

let get c = Atomic.get c
let put w c = Atomic.set c w
