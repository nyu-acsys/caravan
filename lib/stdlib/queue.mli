(** Trusted contracts for the supported subset of [Stdlib.Queue]. *)

type !'a t

exception Empty

(*@ predicate queue (q : 'a t) (values [@implicit] : 'a list) *)

val create : unit -> 'a t
(*@ q = create ()
    ensures queue q [] *)

val push : 'a -> 'a t -> unit
(*@ push x q
    requires queue q values
    ensures queue q (values @ [x]) *)

val pop : 'a t -> 'a
(*@ x = pop q
    requires queue q values
    ensures match values with [] -> false | y :: rest -> x === y && queue q rest
    raises Empty -> values === [] && queue q values *)

val is_empty : 'a t -> bool
(*@ r = is_empty q
    requires queue q values
    ensures queue q values && r = (values === []) *)

val length : 'a t -> int
(*@ n = length q
    requires queue q values
    ensures queue q values && n = List.length values *)

val transfer : 'a t -> 'a t -> unit
(*@ transfer q1 q2
    requires queue q1 values && queue q2 others
    ensures queue q1 [] && queue q2 (others @ values) *)
