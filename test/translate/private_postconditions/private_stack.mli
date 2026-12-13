(** A stack whose operations compute their results after they linearize: what their
    ordinary postconditions say about them is private, and relates them to the stack's
    contents at the linearization point. *)

type 'a t

exception Empty

(*@ predicate stack (t : 'a t) (xs [@implicit] : 'a list) *)

val create : unit -> 'a t
(*@ t = create ()
    ensures stack t [] *)

val push : 'a t -> 'a -> unit
(*@ atomic push t v
    atomic requires stack t xs
    atomic ensures stack t (v :: xs) *)

val to_list : 'a t -> 'a list
(** The elements, the oldest first. *)
(*@ r = atomic to_list t
    atomic requires stack t xs
    atomic ensures stack t xs
    ensures r === Stdlib_model.List.reverse xs *)

val pop_all : 'a t -> 'a list
(*@ r = atomic pop_all t
    atomic requires stack t xs
    atomic ensures stack t []
    ensures r === Stdlib_model.List.reverse xs *)

val top_opt : 'a t -> 'a option
(*@ r = atomic top_opt t
    atomic requires stack t xs
    atomic ensures stack t xs && match xs with [] -> r === None | x :: _ -> r === Some x *)

val top : 'a t -> 'a
(*@ r = atomic top t
    atomic requires stack t xs
    atomic ensures stack t xs
    ensures match xs with [] -> false | x :: _ -> r === x
    raises Empty -> xs = [] *)
