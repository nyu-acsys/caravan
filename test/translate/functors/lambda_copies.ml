(* A lambda in a functor body specialized for two arguments. *)
module type S = sig
  val bump : int ref -> unit
  (*@ bump r requires own r.contents 0 ensures own r.contents 1 *)
end

module G (A : S) = struct
  let client (xs : int list) =
    let r = ref 0 in
    A.bump r;
    List.iter (fun _ -> ()) xs;
    !r
  (*@ v = client xs ensures v = 1 *)
end

module Impl = struct
  let bump (r : int ref) = r := 1
  (*@ bump r requires own r.contents 0 ensures own r.contents 1 *)
end

module Impl2 = struct
  let bump (r : int ref) = r := 1
  (*@ bump r requires own r.contents 0 ensures own r.contents 1 *)
end

module One = G (Impl)
module Two = G (Impl2)
