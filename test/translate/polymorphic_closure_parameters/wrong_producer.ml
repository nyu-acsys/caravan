(* A polymorphic producer that does not establish the specification. *)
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

let none (x : 'a) () : 'a option = None
(*@ r = none x () ensures r === None *)

let client () = Applied.get (none 3) 0
(*@ r = client () ensures r = 3 *)
