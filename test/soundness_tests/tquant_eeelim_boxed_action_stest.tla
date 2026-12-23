---- MODULE tquant_eeelim_boxed_action_stest ----
(* The assumption []~St is [] applied to an action: tlapm's parser accepts
   it (SANY does not), and it is not invariant under stuttering.  Its
   level, as tlapm computes it, is that of a temporal formula.
   The theorem is false: take a behavior in which y changes at every step;
   \EE x : E(x) is valid (insert a stuttering step after each step and let
   x change there). *)
EXTENDS TLAPS
VARIABLE y
St   == y' = y
E(x) == [][~(x' = x) => St]_x /\ []<><<~(x' = x)>>_x

THEOREM ASSUME []~St, \EE x : E(x) PROVE FALSE
<1>1. ASSUME NEW VARIABLE x, E(x) PROVE FALSE
  BY <1>1, PTL DEF E
<1> QED BY <1>1, EEElim
====
sany-rejects: [] followed by action not of form [A]_v
