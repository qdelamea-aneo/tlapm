---- MODULE define_instance_constness_hide_stest ----
(* Like define_instance_constness_stest, with the definition I!P hidden
   when the time of the assumption of <1>1 is computed.
   The theorem is false: x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J0 == INSTANCE InstTimeC WITH c <- 1, d <- 1
THEOREM x = 1 => [](x = 1)
<1> DEFINE I == INSTANCE InstTimeC WITH c <- x, d <- y
<1> HIDE DEF I!P
<1>1. ASSUME I!P PROVE []I!P
  BY <1>1, PTL
<1> QED BY <1>1 DEF I!P
====
\* With SANY, tlapm does not support INSTANCE in a DEFINE step at all.
sany-rejects: INSTANCE in a DEFINE proof step is not supported
