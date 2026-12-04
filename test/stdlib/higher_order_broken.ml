let triple (value : int option) = Option.map (fun amount -> amount * 2) value
(*@ result = triple value
    requires match value with None -> true | Some amount -> 0 <= amount && amount <= 1000
    ensures match value with
      | None -> result === None
      | Some amount -> result === Some (amount * 3) *)
