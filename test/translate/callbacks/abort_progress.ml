(* An exceptional given predicate about the progress, which the function passes on under
   an existential: Raven computes no witness for a predicate's argument. *)
let apply (f : 'a -> unit) (x : 'a) = f x
(*@ apply f x [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list)
    given abort (seen : 'a list) (e : exn)
    requires inv seen
    ensures inv (seen @ [x])
    raises e -> exists s : 'a list. abort s e
    callback () = f x
      requires inv seen
      ensures inv (seen @ [x])
      raises e -> abort seen e *)
