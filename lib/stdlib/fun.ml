(* The verified implementations of the supported subset of [Stdlib.Fun], checked against
   the contracts of fun.mli by [caravan --check-stdlib]. [protect] leaves out the
   standard library's backtrace handling and its [Finally_raised] wrapper, which its
   contract rules out: [finally] may not raise. *)

let protect ~finally work =
  match work () with
  | result ->
      finally ();
      result
  | exception e ->
      finally ();
      raise e
