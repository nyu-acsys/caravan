module Unit = struct
  type t = unit
end

module B = Broken.Make (Unit)
