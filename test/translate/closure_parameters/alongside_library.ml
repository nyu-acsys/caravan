(* A program module's specification of the same function type as a library's: the producer establishes both. *)
type gen = unit -> int option

module type BOUNDED = sig
  (*@ invariant below (g : gen) (n [@implicit] : int) *)
  (*@ closure below (g : gen) (n : int) :
        r = g ()
        ensures match r with None -> true | Some x -> 0 <= x && x < n *)

end

module Clamp (B : BOUNDED) = struct
  let next (g : gen) = match g () with None -> 0 | Some x -> x
  (*@ r = next g [n [@implicit] : int]
      requires B.below g n && 0 < n
      ensures 0 <= r && r < n *)
end

module Local = struct
  (*@ invariant below (g : gen) (n [@implicit] : int) *)
  (*@ closure below (g : gen) (n : int) :
        r = g ()
        ensures match r with None -> true | Some x -> 0 <= x && x < n *)

end

module Applied = Clamp (Local)

let half n () = if n > 0 then Some (n / 2) else None
(*@ r = half n () ensures match r with None -> true | Some x -> 0 <= x && x < n *)

let client () = Applied.next (half 10)
(*@ r = client () ensures 0 <= r && r < 10 *)
