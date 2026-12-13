let touch (cell : int ref) () = cell := 1
(*@ touch cell ()
    requires own cell.contents n
    ensures own cell.contents 1 *)

let named (mutex : Mutex.t) (cell : int ref) = Mutex.protect mutex (touch cell)
let forward (mutex : Mutex.t) (cell : int ref) (f : unit -> unit) = Mutex.protect mutex f
(*@ forward mutex cell f
    requires Ghost.Mutex.context self held && not (Finset.mem mutex held)
      && Guard.is_mutex mutex cell
    ensures Guard.is_mutex mutex cell
    callback () = f ()
      requires exists n : int. own cell.contents n && 0 <= n
      ensures exists m : int. own cell.contents m && 0 <= m *)

let client () =
  let cell = ref 0 in
  let mutex = Mutex.create () in
  named mutex cell;
  forward mutex cell (fun () -> cell := 2)
