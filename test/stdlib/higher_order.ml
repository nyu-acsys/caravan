(* Clients of the bundled higher-order functions of List and Option. *)

let copy (values : int list) =
  let touched = ref false in
  let result =
    List.map
      (fun value ->
        touched := true;
        value)
      values
  in
  assert (!touched = (values <> []));
  result
(*@ result = copy values
    ensures result === values *)

(* The lambda's parameter shares its name with a variable of the callback clause. *)
let rebuild (values : int list) =
  List.fold_right (fun value rest -> value :: rest) values []
(*@ result = rebuild values
    ensures result === values *)

let bump (cell : int ref) (value : int option) =
  Option.iter (fun amount -> cell := !cell + amount) value
(*@ bump cell value
    requires own cell.contents before
    requires 0 <= before && before <= 1000
    requires match value with None -> true | Some amount -> 0 <= amount && amount <= 10
    ensures match value with
      | None -> own cell.contents before
      | Some amount -> own cell.contents (before + amount) *)

let double (value : int option) = Option.map (fun amount -> amount * 2) value
(*@ result = double value
    requires match value with None -> true | Some amount -> 0 <= amount && amount <= 1000
    ensures match value with
      | None -> result === None
      | Some amount -> result === Some (amount * 2) *)

let count (values : int list) =
  let total = ref 0 in
  List.iteri (fun index _ -> total := index + 1) values;
  !total
(*@ result = count values
    requires List.length values < 1000
    ensures result = List.length values *)

let has_zero (values : int list) = List.exists (fun value -> value = 0) values
(*@ result = has_zero values
    ensures result = List.mem 0 values *)

let none_zero (values : int list) = List.for_all (fun value -> value <> 0) values
(*@ result = none_zero values
    ensures result = not (List.mem 0 values) *)

let restore (cell : int ref) =
  Fun.protect
    ~finally:(fun () -> cell := 0)
    (fun () ->
      cell := 5;
      !cell)
(*@ result = restore cell
    requires own cell.contents before
    ensures own cell.contents 0 && result = 5 *)

let cleanup (cell : int ref) =
  Fun.protect ~finally:(fun () -> cell := 0) (fun () -> if !cell > 0 then raise Exit)
(*@ cleanup cell
    requires own cell.contents before
    ensures own cell.contents 0 && before <= 0
    raises Exit -> own cell.contents 0 && before > 0 *)
