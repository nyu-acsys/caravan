(* A parameter operation whose contract owns a field, verified in the application. *)
module type S = sig
  val bump : int ref -> unit
  (*@ bump r requires own r.contents 0 ensures own r.contents 1 *)
end

module G (A : S) = struct
  let client () =
    let r = ref 0 in
    A.bump r;
    !r
  (*@ v = client () ensures v = 1 *)
end

module Impl = struct
  let bump (r : int ref) = r := 1
  (*@ bump r requires own r.contents 0 ensures own r.contents 1 *)
end

module Applied = G (Impl)
