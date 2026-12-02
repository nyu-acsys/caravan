val rev_onto : 'a list -> 'a list -> 'a list
(*@ result = rev_onto xs ys pure
    ensures result === reverse xs @ ys *)
