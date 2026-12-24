---- MODULE define_instance_constness_have_stest ----
(* Like define_instance_constness_stest, with the assumption made by a
   HAVE step.  The theorem is false: x = 1 in the first state, then
   x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J0 == INSTANCE InstTimeC WITH c <- 1, d <- 1
THEOREM x = 1 => [](x = 1)
<1> DEFINE I == INSTANCE InstTimeC WITH c <- x, d <- y
<1>1. I!P => []I!P
  <2>1. HAVE I!P
  <2>2. QED BY <2>1, PTL
<1> QED BY <1>1 DEF I!P
====
sany-rejects: Non-constant TAKE, WITNESS, or HAVE for temporal goal.
