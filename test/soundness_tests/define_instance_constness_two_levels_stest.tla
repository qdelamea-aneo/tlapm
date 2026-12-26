---- MODULE define_instance_constness_two_levels_stest ----
(* Like define_instance_constness_stest, with two levels of INSTANCE.
   The theorem is false: x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J0 == INSTANCE InstTimeMid2 WITH e <- 1
THEOREM x = 1 => [](x = 1)
<1> DEFINE J == INSTANCE InstTimeMid2 WITH e <- x
<1>1. ASSUME J!I!P PROVE []J!I!P
  BY <1>1, PTL
<1> QED BY <1>1 DEF J!I!P
====
\* With SANY, tlapm does not support INSTANCE in a DEFINE step at all.
sany-rejects: INSTANCE in a DEFINE proof step is not supported
