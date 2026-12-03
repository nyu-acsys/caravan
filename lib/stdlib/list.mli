(** Trusted contracts for the supported subset of [Stdlib.List]. *)

val length : 'a list -> int
(*@ result = length values pure
    requires List.length values <= max_int
    ensures result === List.length values *)

val rev : 'a list -> 'a list
(*@ result = rev xs pure
    ensures result === reverse xs *)

val rev_append : 'a list -> 'a list -> 'a list
(*@ result = rev_append xs ys pure
    ensures result === reverse xs @ ys
    variant xs *)

val to_seq : 'a list -> 'a Seq.t [@@caravan.local]
(*@ result = to_seq values
    ensures Seq.persistent result values *)

val of_seq : 'a Seq.t -> 'a list [@@caravan.opens []]
(*@ result = of_seq sequence
    requires Seq.persistent sequence values
    ensures result === values *)

val iter : ('a -> unit) -> 'a list -> unit
(*@ iter f xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires inv seen xs
    ensures inv (seen @ xs) []
    raises e -> abort e
    callback () = f x
      requires match xs with [] -> false | y :: _ -> y === x && inv seen xs
      ensures match xs with [] -> false | _ :: rest -> inv (seen @ [x]) rest
      raises e -> abort e *)

val fold_left : ('acc -> 'a -> 'acc) -> 'acc -> 'a list -> 'acc
(*@ r = fold_left f acc xs [seen [@implicit] : 'a list = []]
    given inv (acc : 'acc) (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires inv acc seen xs
    ensures inv r (seen @ xs) []
    raises e -> abort e
    callback r = f acc x
      requires match xs with [] -> false | y :: _ -> y === x && inv acc seen xs
      ensures match xs with [] -> false | _ :: rest -> inv r (seen @ [x]) rest
      raises e -> abort e *)
