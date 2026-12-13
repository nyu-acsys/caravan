(* Signatures refined by type definitions and substitutions, as in Kcas's interfaces. *)
module Substituted : Ops_intf.Ops with type t := int with type ('x, 'fn) fn := 'fn =
struct
  let clamp c = if c < 0 then 0 else c
end

module Defined : Ops_intf.Ops with type t = int with type ('x, 'fn) fn = 'fn = struct
  type t = int
  type ('x, 'fn) fn = 'fn

  let clamp c = if c < 0 then 0 else c
end
