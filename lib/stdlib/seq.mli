(** Reusable finite snapshots for the supported standard-library operations. *)

type 'a t

(*@ invariant persistent (sequence : 'a t) (values [@implicit] : 'a list) *)

(*@ closure persistent (sequence : 'a Seq.t) (values : 'a list) :
    r = sequence ()
    ensures match values with
      | [] -> r === Seq.Nil
      | v :: rest ->
          (match r with
           | Seq.Nil -> false
           | Seq.Cons (x, tail) -> x === v && Seq.persistent tail rest) *)

val empty : 'a t
(*@ result = empty
    ensures persistent result [] *)
