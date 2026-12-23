---- MODULE tquant_eeelim_temporal_param_stest ----
(* A TEMPORAL parameter T as an assumption stands for an arbitrary
   formula, which need not be invariant under stuttering (tlapm's parser
   accepts [](y' # y), for instance).
   The instance T <- [](y' # y) of this theorem is false: take a behavior
   in which y changes at every step; \EE x : E(x) is valid (insert a
   stuttering step after each step and let x change there), and the
   second assumption is the tautology [](y' # y) => <>[]~(y' = y). *)
EXTENDS TLAPS
VARIABLE y
St   == y' = y
E(x) == [][~(x' = x) => St]_x /\ []<><<~(x' = x)>>_x

THEOREM ASSUME NEW TEMPORAL T, T, T => <>[]~St, \EE x : E(x) PROVE FALSE
<1>1. ASSUME NEW VARIABLE x, E(x) PROVE FALSE
  BY <1>1, PTL DEF E
<1> QED BY <1>1, EEElim
====
sany-rejects: [] followed by action not of form [A]_v
