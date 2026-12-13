(* A functor over a polymorphic closure specification, at a variable and at [int]. *)
module type SINGLE = sig
  (*@ invariant some (g : 'a Single.gen) (x [@implicit] : 'a) *)
  (*@ closure some (g : 'a Single.gen) (x : 'a) :
        r = g ()
        ensures r === Some x *)

end

module Pick (S : SINGLE) = struct
  let get (g : 'a Single.gen) (d : 'a) = match g () with None -> d | Some x -> x
  (*@ r = get g d [x [@implicit] : 'a]
      requires S.some g x
      ensures r === x *)
end

module Applied = Pick (Single)

let const x () = Some x
(*@ r = const x () ensures r === Some x *)

let client x = Applied.get (const x) x
(*@ r = client x ensures r === x *)

let client_int () = Applied.get (const 3) 0
(*@ r = client_int () ensures r = 3 *)
