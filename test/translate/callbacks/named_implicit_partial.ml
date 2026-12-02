(* A call that names an implicit argument names those before it too; Raven infers those
   after it. *)
let rec walk (xs : int list) = match xs with [] -> () | _ :: rest -> walk rest
(*@ with { count = 0 } *)
(*@ walk xs [seen [@implicit] : int list = []] [count [@implicit] : int = 0]
    requires List.length seen >= 0 && count >= 0 *)
