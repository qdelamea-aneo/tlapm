---- MODULE enabled_operator_argument_stest ----
(* ENABLED in an argument of an operator that is not expanded.  With
   ExpandENABLED, the definitions in the scope of ENABLED must be expanded
   before the primed variables are bound.  The argument of F was not visited
   for this, so ENABLED A became A itself, with the hidden definition A.
   Wrong is false: in a state with x = 0, ENABLED A is TRUE, and a step that
   leaves x unchanged does not satisfy A.  With the lemma it gave
   ENABLED A <=> A, hence x = 0 => x' = 1. *)
EXTENDS TLAPS
VARIABLE x
A == x' # x /\ x' = 1
F(u) == u
LEMMA L == \A u : F(u) <=> u
BY DEF F
THEOREM Wrong == F(ENABLED A) <=> A
BY L, ExpandENABLED
====
