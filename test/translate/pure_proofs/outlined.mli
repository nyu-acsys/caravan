val rev_onto_outlined : 'a list -> 'a list -> 'a list
(*@ result = rev_onto_outlined xs ys pure
    ensures result === reverse xs @ ys
    variant xs *)
