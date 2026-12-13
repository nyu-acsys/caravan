(** Contracts for the supported subset of [Stdlib.Option]. *)

val map : ('a -> 'b) -> 'a option -> 'b option
(*@ r = map f o
    given pre (x : 'a)
    given post (x : 'a) (y : 'b)
    given abort (e : exn)
    requires match o with None -> true | Some x -> pre x
    ensures match o with
      | None -> r === None
      | Some x -> (match r with None -> false | Some y -> post x y)
    raises e -> abort e
    callback y = f x
      requires match o with None -> false | Some z -> z === x && pre x
      ensures post x y
      raises e -> abort e *)

val iter : ('a -> unit) -> 'a option -> unit
(*@ iter f o
    given pre (x : 'a)
    given post (x : 'a)
    given abort (e : exn)
    requires match o with None -> true | Some x -> pre x
    ensures match o with None -> true | Some x -> post x
    raises e -> abort e
    callback () = f x
      requires match o with None -> false | Some z -> z === x && pre x
      ensures post x
      raises e -> abort e *)
