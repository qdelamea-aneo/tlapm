---- MODULE names_declared_again_test ----
(* A constant or variable that a submodule declares again is the one of the
   enclosing module (SANY warns). *)
EXTENDS TLAPS
CONSTANT c
VARIABLE x
P == <<c>>
A == x' = 1
---- MODULE U ----
CONSTANT c
VARIABLE x
THEOREM P = <<c>>
  BY DEF P
THEOREM A <=> (x' = 1)
  BY DEF A
THEOREM ~ ENABLED (A /\ x' = 2)
  BY ExpandENABLED DEF A
====
====
nostderr: status:failed
