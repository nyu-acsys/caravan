The contracts of a nested module can use the predicates of the enclosing signature, both
in the implementation and for clients of the interface.

  $ caravan --shh cell.ml
  Verification successful.

  $ mkdir client && cp cell.mli ops_intf.ml client.ml client/
  $ caravan --shh client/client.ml
  Verification successful.
