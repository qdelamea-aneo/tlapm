---- MODULE define_instance_constness_stest ----
(* The theorem is false: x = 1 in the first state, then x = 0.

   I!P is x = 1.  The definition I!P is made by an INSTANCE in a DEFINE
   step.  It kept the mark "constant" that P has in InstTimeC, so the
   assumption I!P of step <1>1 was taken to hold always. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
\* SANY needs this instance to load InstTimeC:
\* https://github.com/tlaplus/tlaplus/issues/473
J0 == INSTANCE InstTimeC WITH c <- 1, d <- 1
THEOREM x = 1 => [](x = 1)
<1> DEFINE I == INSTANCE InstTimeC WITH c <- x, d <- y
<1>1. ASSUME I!P PROVE []I!P
  BY <1>1, PTL
<1> QED BY <1>1 DEF I!P
====
\* With SANY, tlapm does not support INSTANCE in a DEFINE step at all.
sany-rejects: INSTANCE in a DEFINE proof step is not supported
