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

val iteri : (int -> 'a -> unit) -> 'a list -> unit
(*@ iteri f xs
    given inv (seen : 'a list) (remaining : 'a list)
    given abort (e : exn)
    requires List.length xs <= max_int
    requires inv [] xs
    ensures inv xs []
    raises e -> abort e
    callback () = f i x [seen [@implicit] : 'a list] [remaining [@implicit] : 'a list]
      requires inv seen remaining
      requires match remaining with [] -> false | y :: _ -> y === x && i = List.length seen
      ensures match remaining with [] -> false | _ :: rest -> inv (seen @ [x]) rest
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

val map : ('a -> 'b) -> 'a list -> 'b list
(*@ r = map f xs [seen [@implicit] : 'a list = []] [mapped [@implicit] : 'b list = []]
    given inv (seen : 'a list) (mapped : 'b list) (remaining : 'a list)
    given abort (e : exn)
    requires inv seen mapped xs
    ensures inv (seen @ xs) (mapped @ r) []
    raises e -> abort e
    callback y = f x
      requires match xs with [] -> false | z :: _ -> z === x && inv seen mapped xs
      ensures match xs with [] -> false | _ :: rest -> inv (seen @ [x]) (mapped @ [y]) rest
      raises e -> abort e *)

val fold_right : ('a -> 'acc -> 'acc) -> 'a list -> 'acc -> 'acc
(*@ r = fold_right f xs acc [before [@implicit] : 'a list = []]
    given inv (acc : 'acc) (remaining : 'a list) (folded : 'a list)
    given abort (e : exn)
    requires inv acc (before @ xs) []
    ensures inv r before xs
    raises e -> abort e
    callback r = f x acc
      requires match xs with [] -> false | y :: rest -> y === x && inv acc (before @ [x]) rest
      ensures inv r before xs
      raises e -> abort e *)

val for_all : ('a -> bool) -> 'a list -> bool
(*@ r = for_all f xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list) (remaining : 'a list) (holds : bool)
    given abort (e : exn)
    requires inv seen xs true
    ensures exists checked [@ghost] unchecked [@ghost] : 'a list.
      inv checked unchecked r && (r -> unchecked = [])
    raises e -> abort e
    callback b = f x
      requires match xs with [] -> false | y :: _ -> y === x && inv seen xs true
      ensures match xs with [] -> false | _ :: rest -> inv (seen @ [x]) rest b
      raises e -> abort e *)

val exists : ('a -> bool) -> 'a list -> bool
(*@ r = exists f xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list) (remaining : 'a list) (found : bool)
    given abort (e : exn)
    requires inv seen xs false
    ensures exists checked [@ghost] unchecked [@ghost] : 'a list.
      inv checked unchecked r && (not r -> unchecked = [])
    raises e -> abort e
    callback b = f x
      requires match xs with [] -> false | y :: _ -> y === x && inv seen xs false
      ensures match xs with [] -> false | _ :: rest -> inv (seen @ [x]) rest b
      raises e -> abort e *)
