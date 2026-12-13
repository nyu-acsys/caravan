let read () =
  let c = Cell.make 3 in
  Cell.Reader.get c + Cell.Refined.get c
(*@ r = read () ensures r = 6 *)
