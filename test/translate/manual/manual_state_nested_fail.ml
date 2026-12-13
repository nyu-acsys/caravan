let invalid (cell : int Atomic.t Atomic.t) =
  Atomic.get
    (Atomic.get
       cell
       (*@ Ghost.Carry.scope (fun step () ->
       let result = step () in
       (result, result)) *))
(*@ manual *)
(*@ result = invalid cell requires own cell inner && own inner 0 *)
