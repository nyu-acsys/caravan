module Logged = struct
  let pick ~first a b = if first then b else a
end

module Plain = struct
  let pick a _ = a
end
