A functor's parameter can declare a closure specification of a polymorphic closure type:
the functor's body is verified once for all types, and clients use the application at a
type variable and at an instance:

  $ caravan --shh pick.ml
  Verification successful.

A polymorphic producer that does not establish the library's specification:

  $ caravan --shh wrong_producer.ml
  [Error] File "wrong_producer.ml", line 19, columns 8-8:
  19 | let none (x : 'a) () : 'a option = None
               ^
  Verification Error: A postcondition may not hold at this return point.
  File "./single.mli", line 7, columns 14-26:
  7 |       ensures r === Some x *)
                    ^^^^^^^^^^^^
  Related Location: This assertion may not hold.
  [1]
