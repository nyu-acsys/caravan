type t

(*@ predicate cell (c : t) (v [@implicit] : int) *)

include Ops_intf.Ops with type t := t with type ('x, 'fn) fn := 'fn
(*@ r = atomic get c
    atomic requires cell c v
    atomic ensures r = v && cell c v *)
(*@ atomic put w c
    atomic requires cell c v
    atomic ensures cell c w *)
