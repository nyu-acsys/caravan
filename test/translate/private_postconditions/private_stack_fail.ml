type 'a t = 'a list Atomic.t

exception Empty

let create () = Atomic.make []

let rec push t value =
  let before = Atomic.get t in
  if not (Atomic.compare_and_set t before (value :: before)) then push t value

(* The list is reversed after the read that linearizes. *)
let to_list t = List.rev @@ Atomic.get t
let pop_all t = Atomic.exchange t [] |> List.rev
let top_opt t = match Atomic.get t with [] -> None | x :: _ -> Some x
let of_option = function None -> raise Empty | Some x -> x

(* Linearizes in top_opt, and raises after it. *)
let top t = top_opt t |> of_option
