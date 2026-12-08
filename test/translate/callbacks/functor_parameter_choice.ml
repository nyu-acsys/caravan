(* A wrong choice for a functor parameter's operation. *)
module type S = sig
  val apply : (unit -> unit) -> unit
  (*@ apply f
      given pre
      given post
      requires pre
      ensures post
      callback () = f ()
        requires pre
        ensures post *)
end

module G (A : S) = struct
  let client () =
    let r = ref 0 in
    A.apply (fun () -> r := 2);
    !r
  (*@ v = client () ensures v = 2 *)
end

module Impl = struct
  let apply (f : unit -> unit) = f ()
  (*@ apply f
      given pre
      given post
      requires pre
      ensures post
      callback () = f ()
        requires pre
        ensures post *)
end

module Applied = G (Impl)
