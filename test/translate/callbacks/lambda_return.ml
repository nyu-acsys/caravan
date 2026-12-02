(* Ghost code at the return of a lambda whose body has no step to attach it to: a proof
   after the lambda, as after a function. It names the callback's names and the caller's,
   which the closure captures. *)
let walk (values : int list) =
  let total = List.length values in
  List.iter
    (fun _ -> ())
    (*@ proof
          assert (total = total);
          match xs with
          | [] -> ()
          | _ :: rest -> Stdlib_model.List.append_assoc seen [ x ] rest *)
    values

(*@ given inv seen remaining = seen @ remaining === values *)
(*@ walk values
    requires List.length values <= max_int
    ensures true *)

(* Without the step, the lambda's postcondition does not follow. *)
let walk_unproved (values : int list) = List.iter (fun _ -> ()) values
(*@ given inv seen remaining = seen @ remaining === values *)
(*@ walk_unproved values
    ensures true *)
