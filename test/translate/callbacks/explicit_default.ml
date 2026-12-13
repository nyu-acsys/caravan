(* A default is given for implicit ghost parameters only. *)
let second (xs : int list) = match xs with _ :: x :: _ -> x | _ -> 0
(*@ r = second xs [start : int list = []]
    requires List.length xs >= 2 *)
