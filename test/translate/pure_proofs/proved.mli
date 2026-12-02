val rev_onto : 'a list -> 'a list -> 'a list
(*@ result = rev_onto xs ys pure
    ensures result === reverse xs @ ys
    variant xs *)

val rev : 'a list -> 'a list
(*@ result = rev xs pure
    ensures result === reverse xs *)

val pair : int -> int -> int list
(*@ result = pair x y
    ensures result === [ x; y ] *)
