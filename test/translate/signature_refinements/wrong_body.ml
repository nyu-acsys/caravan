module Substituted : Ops_intf.Ops with type t := int with type ('x, 'fn) fn := 'fn =
struct
  let clamp c = c
end
