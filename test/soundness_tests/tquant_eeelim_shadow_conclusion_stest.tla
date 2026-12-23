---- MODULE tquant_eeelim_shadow_conclusion_stest ----
(* The conclusion of the fact mentions the variable that the fact declares
   (through the definition P); that variable has the name of a declared
   variable, so the conclusion is printed like the goal.
   The fact <1>1 is trivially valid.  The theorem is false: take a
   behavior in which the declared x is always 1; \EE x : [](x = 0) holds. *)
EXTENDS TLAPS
VARIABLE x
P(a) == [](a = 0)

THEOREM ASSUME \EE z : P(z) PROVE P(x)
<1>1. ASSUME NEW VARIABLE x, P(x) PROVE P(x)
  BY <1>1
<1> QED BY <1>1, EEElim
====
sany-rejects: Multiply-defined symbol
