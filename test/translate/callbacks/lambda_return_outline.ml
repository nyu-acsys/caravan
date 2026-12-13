(* The outline form of ghost code at a lambda's return: at (fun ...) on return e. *)
let walk (values : int list) = List.iter (fun _ -> ()) values
(*@ walk values
    ensures true *)
