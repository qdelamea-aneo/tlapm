---- MODULE define_instance_constness_parametrised_stest ----
(* The theorem is false: y = 1 in the first state, then y = 0.

   I(1)!R is y = 1.  The operator I!R was marked "constant", as R is in
   InstTimeC, so its application to the constant 1 was taken to be
   constant. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J0 == INSTANCE InstTimeC WITH c <- 1, d <- 1
THEOREM y = 1 => [](y = 1)
<1> DEFINE I(a) == INSTANCE InstTimeC WITH c <- a, d <- y
<1>1. ASSUME I(1)!R PROVE []I(1)!R
  BY <1>1, PTL
<1> QED BY <1>1 DEF I!R
====
\* With SANY, tlapm does not support INSTANCE in a DEFINE step at all.
sany-rejects: INSTANCE in a DEFINE proof step is not supported
