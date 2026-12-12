module Logged : Arith_intf.Arith with type ('x, 'fn) fn := first:bool -> 'fn
(*@ r = pick first a b ensures if first then r = a else r = b *)

module Plain : Arith_intf.Arith with type ('x, 'fn) fn := 'fn
(*@ r = choose a b ensures r = a *)
