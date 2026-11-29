(* A lambda that does not keep the caller's choice of the given predicate. *)
let rec apply_all (f : 'a -> unit) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      apply_all f rest
(*@ apply_all f xs
    given inv (u : unit)
    requires inv ()
    ensures inv ()
    callback () = f x
      requires inv ()
      ensures inv () *)

let reset (xs : int list) =
  let flag = ref true in
  apply_all (fun _ -> flag := false) xs;
  !flag
(*@ r = reset xs
    ensures r *)
