------------------------------- MODULE TrouTemps -------------------------------
(* Theorem T is cited in its own proof.  It is false for y = 1, 0, 1, 0, ...  *)
EXTENDS TLAPS
VARIABLE y
A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)

THEOREM T == A \/ []~A
<1>1. ~A
  <2>1. SUFFICES ASSUME A PROVE FALSE  OBVIOUS
  <2>. QED BY <2>1, T, PTL DEF A
<1>. QED BY <1>1, PTL
================================================================================
