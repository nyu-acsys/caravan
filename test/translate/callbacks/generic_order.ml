(* A polymorphic function whose contract applies a logical function shares a functor with
   the higher-order function after it, whose callback clause still names the type variable
   of its own parameters. *)
let rec rev_onto (xs : 'a list) (ys : 'a list) =
  match xs with [] -> ys | x :: rest -> rev_onto rest (x :: ys)
(*@ result = rev_onto xs ys pure
    ensures reverse result === reverse result *)

let rec iter (f : 'a -> unit) (xs : 'a list) =
  match xs with
  | [] -> ()
  | x :: rest ->
      f x;
      iter f rest
(*@ with { seen = seen @ [x] } *)
(*@ Ghost.scope (fun step ->
            let result = step () in
            append_assoc seen [x] rest;
            result) *)
(*@ proof append_empty seen *)
(*@ manual *)
(*@ iter f xs [seen [@implicit] : 'a list = []]
    given inv (seen : 'a list) (remaining : 'a list)
    requires inv seen xs
    ensures inv (seen @ xs) []
    callback () = f x
      requires match xs with [] -> false | y :: _ -> y === x && inv seen xs
      ensures match xs with [] -> false | _ :: rest -> inv (seen @ [x]) rest *)
