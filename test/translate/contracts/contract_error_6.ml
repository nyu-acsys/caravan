let m (x : int) = x
(*@ r = m x
    ensures exists y [@implicit] : int. y = r *)
