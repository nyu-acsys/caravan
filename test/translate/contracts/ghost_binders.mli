val first : 'a -> 'a list -> 'a
(*@ r = first default xs
    ensures xs = [] -> r === default
    ensures xs <> [] -> exists rest : 'a list. xs === r :: rest *)

val exists : int list -> bool
(*@ r = exists xs
    ensures r <-> xs <> [] *)

val beyond : int -> int
(*@ r = beyond x
    ensures exists n [@ghost] : int. n = 4611686018427387903 + 1 *)
