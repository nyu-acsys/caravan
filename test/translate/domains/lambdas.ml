(* Spawned lambdas whose bodies are not a call of a task: each is a task of its own, whose
   contract the spawn's choices give. *)
exception Negative

let doubled () =
  let cell = ref 7 in
  let domain =
    Domain.spawn (fun () ->
        cell := !cell + 1;
        !cell * 2)
  in
  let result = Domain.join domain in
  result + !cell
(*@ result = doubled () ensures result = 24 *)

let checked (value : int) =
  let domain = Domain.spawn (fun () -> if value < 0 then raise Negative else value) in
  match Domain.join domain with result -> result | exception Negative -> 0
(*@ result = checked value ensures result >= 0 *)

let bounded (limit : int) =
  let cell = ref 0 in
  let domain = Domain.spawn (fun () -> cell := 1) in
  Domain.join domain;
  !cell
(*@ result = bounded limit requires limit > 0 ensures result <= limit *)

(* A spawned call of a task without a facade has one, from the task's contract. *)
let work (cell : int ref) = cell := !cell + 1
(*@ work cell
    requires own cell.contents n && n < max_int
    ensures own cell.contents (n + 1) *)

let increment () =
  let cell = ref 7 in
  let domain = Domain.spawn (fun () -> work cell) in
  Domain.join domain;
  !cell
(*@ result = increment () ensures result = 8 *)

(* Choices written after the spawn. *)
let inline () =
  let cell = ref 7 in
  let domain =
    Domain.spawn (fun () ->
        cell := !cell + 1;
        !cell)
    (*@ given pre = own cell.contents 7
        given post r = own cell.contents 8 && r = 8 *)
  in
  Domain.join domain
(*@ result = inline () ensures result = 8 *)

(* Proof steps inside the lambda, and a ghost value of the caller that the precondition
   determines. *)
let stepped (cell : int ref) =
  let domain = Domain.spawn (fun () -> cell := !cell + 1) in
  Domain.join domain;
  let final = !cell in
  final

let ghostly (cell : int ref) =
  let domain = Domain.spawn (fun () -> cell := !cell + 1) in
  Domain.join domain
(*@ ghostly cell
    requires own cell.contents n && n < max_int
    ensures own cell.contents (n + 1) *)
