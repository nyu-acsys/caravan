let picked () = Arith.Logged.pick ~first:false 1 2
(*@ r = picked () ensures r = 2 *)
