---- MODULE instance_time_nested_hyp_case_stest ----
(* The imported theorem cited under SUFFICES and CASE.  The theorem is
   false: x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeD WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
<1>1. SUFFICES ASSUME x = 1 PROVE <>[](x = 1)  OBVIOUS
<1>2. CASE [](x = 1)  BY <1>2, PTL
<1>3. CASE ~[](x = 1)
  <2>1. <>[](x = 1)  BY <1>1, I!L, PTL
  <2> QED BY <2>1
<1> QED BY <1>2, <1>3
====
sany-rejects: Non-constant CASE for temporal goal.
