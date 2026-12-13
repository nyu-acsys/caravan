let rec truncated l () =
  match l with [] -> Seq.Nil | x :: _ -> Seq.Cons (x, truncated [])

let make l = truncated l
(*@ result = make l
    ensures Seq.persistent result l *)
