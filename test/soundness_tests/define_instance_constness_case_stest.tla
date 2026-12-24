---- MODULE define_instance_constness_case_stest ----
(* Like define_instance_constness_stest, with the assumption made by a
   CASE step.  The theorem is false: x = 1 in the first state, then
   x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J0 == INSTANCE InstTimeC WITH c <- 1, d <- 1
THEOREM x = 1 => [](x = 1)
<1> DEFINE I == INSTANCE InstTimeC WITH c <- x, d <- y
<1>1. CASE I!P
  <2>1. []I!P BY <1>1, PTL
  <2> QED BY <2>1, PTL DEF I!P
<1>2. CASE ~I!P
  BY <1>2 DEF I!P
<1> QED BY <1>1, <1>2
====
sany-rejects: Non-constant CASE for temporal goal.
