---- MODULE define_instance_constness_implicit_stest ----
(* Like define_instance_constness_stest, with the implicit substitution
   of the variables c and d for the constants of the same names.
   The theorem is false: c = 1 in the first state, then c = 0. *)
EXTENDS TLAPS, Integers
J0 == INSTANCE InstTimeC WITH c <- 1, d <- 1
VARIABLES c, d
THEOREM c = 1 => [](c = 1)
<1> DEFINE I == INSTANCE InstTimeC
<1>1. ASSUME I!P PROVE []I!P
  BY <1>1, PTL
<1> QED BY <1>1 DEF I!P
====
\* With SANY, tlapm does not support INSTANCE in a DEFINE step at all.
sany-rejects: INSTANCE in a DEFINE proof step is not supported
