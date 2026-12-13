module X = struct
  let first = function [] -> raise Not_found | y :: _ -> y
end
