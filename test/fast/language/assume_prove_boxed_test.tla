---- MODULE assume_prove_boxed_test ----
(* This says that y = 1 is always true if x = 1 is always true.  It is not
   []ASSUME x = 1 PROVE y = 1, and neither parser reads it. *)
EXTENDS TLAPS
VARIABLES x, y
THEOREM []ASSUME x = 1 []PROVE y = 1
  OBVIOUS
====
result: 3
stderr: (form \[\]ASSUME|Could not parse)
nostderr: status:proved
