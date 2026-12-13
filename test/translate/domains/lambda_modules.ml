(* Spawned lambdas in a module and in a functor, whose proof module is created for its
   facades. *)
module Plain = struct
  let doubled () =
    let cell = ref 7 in
    let domain =
      Domain.spawn (fun () ->
          cell := !cell + 1;
          !cell * 2)
    in
    Domain.join domain
  (*@ result = doubled () ensures result = 16 *)
end

module Worker () = struct
  let doubled (x : int) =
    let domain =
      Domain.spawn (fun () -> if x < 100 then x * 2 else 0)
      (*@ given pre = 0 <= x && x < 100
          given post r = r = x * 2 *)
    in
    Domain.join domain
  (*@ result = doubled x requires 0 <= x && x < 100 ensures result = x * 2 *)
end

module First = Worker ()

let use () = First.doubled 21 + Plain.doubled ()
(*@ result = use () ensures result = 58 *)
