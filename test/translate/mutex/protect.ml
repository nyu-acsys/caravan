exception Failed

let bump (mutex : Mutex.t) (cell : int ref) =
  Mutex.protect mutex (fun () -> if !cell < 50 then cell := !cell + 1)

let read (mutex : Mutex.t) (cell : int ref) = Mutex.protect mutex (fun () -> !cell)

let checked (mutex : Mutex.t) (cell : int ref) =
  Mutex.protect mutex (fun () ->
      cell := 1;
      if !cell > 0 then raise Failed)

let client () =
  let cell = ref 0 in
  let mutex = Mutex.create () in
  bump mutex cell;
  let value = read mutex cell in
  assert (value >= 0);
  (try checked mutex cell with Failed -> ());
  bump mutex cell
