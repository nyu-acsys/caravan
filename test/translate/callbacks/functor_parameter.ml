(* A higher-order operation of a functor parameter, applied to two arguments. *)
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

module Twice = struct
  let apply (f : unit -> unit) =
    let () = f () in
    ()
  (*@ apply f
      given pre
      given post
      requires pre
      ensures post
      callback () = f ()
        requires pre
        ensures post *)
end

module Again = G (Twice)
