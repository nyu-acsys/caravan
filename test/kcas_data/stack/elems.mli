(** Trusted contracts for kcas_data's [Elems], an immutable list with its length. Its
    empty value is a cyclic record built with [Obj.magic]. *)

type !'a t

val values : 'a t -> 'a list
(** Ghost: the elements, as a logical list. Not part of [Elems]; nothing runs it. *)
(*@ result = values t pure *)

val empty : 'a t
(*@ result = empty
    ensures values result === [] *)

val tl_safe : 'a t -> 'a t
(*@ result = tl_safe t pure
    ensures values result === (match values t with [] -> [] | _ :: rest -> rest) *)

val tl_or_retry : 'a t -> 'a t
(*@ result = tl_or_retry t
    ensures match values t with [] -> false | _ :: rest -> values result === rest
    raises Kcas.Retry.Later -> values t === [] *)

val length : 'a t -> int
(*@ result = length t pure
    ensures result = List.length (values t) *)

val cons : 'a -> 'a t -> 'a t
(*@ result = cons value t pure
    ensures values result === value :: values t *)

val hd_opt : 'a t -> 'a option
(*@ result = hd_opt t pure
    ensures match values t with [] -> result === None | v :: _ -> result === Some v *)

val hd_or_retry : 'a t -> 'a
(*@ result = hd_or_retry t
    ensures match values t with [] -> false | v :: _ -> result === v
    raises Kcas.Retry.Later -> values t === [] *)

val hd_unsafe : 'a t -> 'a
(*@ result = hd_unsafe t
    requires values t =/= []
    ensures match values t with [] -> false | v :: _ -> result === v *)

val fold : ('b -> 'a -> 'b) -> 'b -> 'a t -> 'b
(*@ r = fold f acc t
    given inv (acc : 'b) (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires inv acc [] (values t)
    ensures inv r (values t) []
    raises e -> abort e
    callback r = f acc x [seen [@implicit] : 'a list] [remaining [@implicit] : 'a list]
      requires inv acc seen remaining
      requires match remaining with [] -> false | y :: _ -> y === x
      ensures match remaining with [] -> false | _ :: rest -> inv r (seen @ [x]) rest
      raises e -> abort e *)

val iter : ('a -> unit) -> 'a t -> unit
(*@ iter f t
    given inv (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires inv [] (values t)
    ensures inv (values t) []
    raises e -> abort e
    callback () = f x [seen [@implicit] : 'a list] [remaining [@implicit] : 'a list]
      requires inv seen remaining
      requires match remaining with [] -> false | y :: _ -> y === x
      ensures match remaining with [] -> false | _ :: rest -> inv (seen @ [x]) rest
      raises e -> abort e *)

val to_seq : 'a t -> 'a Seq.t
(*@ result = to_seq t
    ensures Seq.persistent result (values t) *)

val of_seq_rev : 'a Seq.t -> 'a t
(*@ result = of_seq_rev sequence
    requires Seq.persistent sequence xs
    ensures values result === List.rev xs *)
