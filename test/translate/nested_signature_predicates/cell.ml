type t = int Atomic.t

let make v = Atomic.make v

module Reader = struct
  let get c = Atomic.get c
end

module Refined = struct
  let get c = Atomic.get c
end
