(** Contracts for the supported subset of [Stdlib.Fun]. *)

val protect : finally:(unit -> unit) -> (unit -> 'a) -> 'a
(*@ r = protect finally work
    given pre
    given between
    given finished
    given post (r : 'a)
    given abort (e : exn)
    requires pre
    ensures finished && post r
    raises e -> finished && abort e
    callback r = work ()
      requires pre
      ensures between && post r
      raises e -> between && abort e
    callback () = finally ()
      requires between
      ensures finished
      raises _ -> false *)
