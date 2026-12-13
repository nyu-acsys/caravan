let bump (mutex : Mutex.t) (cell : int ref) =
  Mutex.protect mutex (fun () -> cell := !cell + 1)

let spoil (cell : int ref) () = cell := -1
(*@ spoil cell ()
    requires own cell.contents n
    ensures own cell.contents (-1) *)

let spoiled (mutex : Mutex.t) (cell : int ref) = Mutex.protect mutex (spoil cell)
