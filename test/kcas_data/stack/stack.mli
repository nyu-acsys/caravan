open Kcas

(** Last-In First-Out (LIFO) stack.

    The interface provides a subset of the OCaml [Stdlib.Stack] module.
    [add_seq] is not provided at all. Compositional versions of {!iter},
    {!fold}, {!pop}, and {!top} are not provided.

    The implementation is essentially a
    {{:https://en.wikipedia.org/wiki/Treiber_stack}Treiber stack} with
    randomized exponential backoff and support for constant time {!length}. *)

(** {1 Common interface} *)

type !'a t
(** The type of stacks containing elements of type ['a]. *)
(*@ predicate stack (s : 'a t) (xs [@implicit] : 'a list) *)

(* The transaction [xt] has read [s] with the elements [before] and holds [now]. *)
(*@ predicate logged (xt : 'x Kcas.Xt.t) (s : 'a t) (before [@implicit] : 'a list)
      (now [@implicit] : 'a list) *)

exception Empty
(** Raised when {!pop} or {!top} is applied to an empty stack. *)

val create : unit -> 'a t
(** [create ()] returns a new empty stack. *)
(*@ s = create ()
    ensures stack s [] *)

val copy : 'a t -> 'a t
(** [copy s] returns a copy of the stack [s]. *)
(*@ r = copy s
    requires stack s xs
    ensures stack s xs && stack r xs *)

val of_seq : 'a Seq.t -> 'a t
(** [of_seq xs] creates a stack from the sequence [xs]. *)
(*@ s = of_seq sequence
    requires Seq.persistent sequence xs
    ensures stack s (List.rev xs) *)

(** {1 Compositional interface} *)

module Xt :
  Stack_intf.Ops
    with type 'a t := 'a t
    with type ('x, 'fn) fn := xt:'x Xt.t -> 'fn
    with type ('x, 'fn) blocking_fn := xt:'x Xt.t -> 'fn
(** Explicit transaction log passing on stacks. *)
(*@ r = is_empty xt s
    requires logged xt s before now
    ensures logged xt s before now && (not r || now === []) *)
(*@ r = length xt s
    requires logged xt s before now
    ensures logged xt s before now && r = List.length now *)
(*@ clear xt s
    requires logged xt s before now
    ensures logged xt s before [] *)
(*@ swap xt s1 s2
    requires logged xt s1 before1 now1 && logged xt s2 before2 now2
    ensures logged xt s1 before1 now2 && logged xt s2 before2 now1 *)
(*@ r = to_seq xt s
    requires logged xt s before now
    ensures logged xt s before now && Seq.persistent r now *)
(*@ push xt x s
    requires logged xt s before now
    ensures logged xt s before (x :: now) *)
(*@ r = pop_opt xt s
    requires logged xt s before now
    ensures match now with
      | [] -> r === None && logged xt s before []
      | x :: rest -> r === Some x && logged xt s before rest *)
(*@ r = pop_all xt s
    requires logged xt s before now
    ensures logged xt s before [] && Seq.persistent r now *)
(*@ r = pop_blocking xt s
    requires logged xt s before now
    ensures match now with [] -> false | x :: rest -> r === x && logged xt s before rest
    raises Kcas.Retry.Later -> now === [] && logged xt s before now *)
(*@ r = top_opt xt s
    requires logged xt s before now
    ensures logged xt s before now
      && match now with [] -> r === None | x :: _ -> r === Some x *)
(*@ r = top_blocking xt s
    requires logged xt s before now
    ensures logged xt s before now && match now with [] -> false | x :: _ -> r === x
    raises Kcas.Retry.Later -> now === [] && logged xt s before now *)

(** {1 Non-compositional interface} *)

include
  Stack_intf.Ops
    with type 'a t := 'a t
    with type ('x, 'fn) fn := 'fn
    with type ('x, 'fn) blocking_fn := ?timeoutf:float -> 'fn
(*@ r = atomic is_empty s
    atomic requires stack s xs
    atomic ensures stack s xs && (not r || xs === []) *)
(*@ r = atomic length s
    atomic requires stack s xs
    atomic ensures stack s xs && r = List.length xs *)
(*@ atomic clear s
    atomic requires stack s xs
    atomic ensures stack s [] *)
(*@ atomic swap s1 s2
    atomic requires stack s1 xs1 && stack s2 xs2
    atomic ensures stack s1 xs2 && stack s2 xs1
    atomic raises Kcas.Timeout.Timeout -> false *)
(*@ r = atomic to_seq s
    atomic requires stack s xs
    atomic ensures stack s xs
    ensures Seq.persistent r xs *)
(*@ atomic push x s
    atomic requires stack s xs
    atomic ensures stack s (x :: xs) *)
(*@ r = atomic pop_opt s
    atomic requires stack s xs
    atomic ensures match xs with
      | [] -> r === None && stack s []
      | x :: rest -> r === Some x && stack s rest *)
(*@ r = atomic pop_all s
    atomic requires stack s xs
    atomic ensures stack s []
    ensures Seq.persistent r xs *)
(*@ r = atomic pop_blocking timeoutf s
    atomic requires stack s xs
    atomic ensures match xs with [] -> false | _ :: rest -> stack s rest
    ensures match xs with [] -> false | x :: _ -> r === x
    atomic raises Kcas.Timeout.Timeout -> stack s xs *)
(*@ r = atomic top_opt s
    atomic requires stack s xs
    atomic ensures stack s xs && match xs with [] -> r === None | x :: _ -> r === Some x *)
(*@ r = atomic top_blocking timeoutf s
    atomic requires stack s xs
    atomic ensures stack s xs && match xs with [] -> false | x :: _ -> r === x
    atomic raises Kcas.Timeout.Timeout -> stack s xs *)

val pop : 'a t -> 'a
(** [pop s] removes and returns the topmost element in stack [s], or raises
    {!Empty} if the stack is empty. *)
(*@ r = atomic pop s
    atomic requires stack s xs
    atomic ensures match xs with [] -> stack s [] | _ :: rest -> stack s rest
    ensures match xs with [] -> false | x :: _ -> r === x
    raises Empty -> xs === [] *)

val top : 'a t -> 'a
(** [top s] returns the topmost element in stack [s], or raises {!Empty} if the
    stack is empty. *)
(*@ r = atomic top s
    atomic requires stack s xs
    atomic ensures stack s xs
    ensures match xs with [] -> false | x :: _ -> r === x
    raises Empty -> xs === [] *)

val iter : ('a -> unit) -> 'a t -> unit
(** [iter f s] is equivalent to [Seq.iter f (to_seq s)]. *)
(*@ iter f s
    given inv (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires stack s xs && inv [] xs
    ensures stack s xs && inv xs []
    raises e -> stack s xs && abort e
    callback () = f x [seen [@implicit] : 'a list] [remaining [@implicit] : 'a list]
      requires inv seen remaining && (match remaining with [] -> false | y :: _ -> y === x)
      ensures match remaining with [] -> false | _ :: rest -> inv (seen @ [x]) rest
      raises e -> abort e *)

val fold : ('b -> 'a -> 'b) -> 'b -> 'a t -> 'b
(** [fold f s] is equivalent to [Seq.fold_left f a (to_seq s)]. *)
(*@ r = fold f a s
    given inv (acc : 'b) (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires stack s xs && inv a [] xs
    ensures stack s xs && inv r xs []
    raises e -> stack s xs && abort e
    callback r = f acc x [seen [@implicit] : 'a list] [remaining [@implicit] : 'a list]
      requires inv acc seen remaining && (match remaining with [] -> false | y :: _ -> y === x)
      ensures match remaining with [] -> false | _ :: rest -> inv r (seen @ [x]) rest
      raises e -> abort e *)
