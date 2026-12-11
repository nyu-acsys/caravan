(* A transaction in a lambda, which unfolds and folds the interface's predicates. *)
let swap (a : int Txn.loc) (b : int Txn.loc) =
  Txn.commit { tx = (fun ~xt -> Txn.swap ~xt a b) }
(*@ atomic swap a b [x [@implicit] : int] [y [@implicit] : int]
    atomic requires Txn.locs (a :: b :: [] : int Txn.loc list) (x :: y :: [])
    atomic ensures Txn.locs (a :: b :: [] : int Txn.loc list) (y :: x :: []) *)

(* A transaction forwarded as a partial application, over locations of any type. *)
let exchange a b = Txn.commit { tx = Txn.swap_logged a b }

(* A transaction over locations whose type names the function's own variable ['a], which
   is not [commit]'s ['a]. *)
let exchange_lists (a : 'a list Txn.loc) (b : 'a list Txn.loc) =
  Txn.commit { tx = Txn.swap_logged a b }
