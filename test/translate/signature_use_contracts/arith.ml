module Logged = struct
  let pick ~first a b = if first then a else b
end

module Plain = struct
  let pick a _ = a
end
