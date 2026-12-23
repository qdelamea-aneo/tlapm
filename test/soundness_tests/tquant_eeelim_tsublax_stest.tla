---- MODULE tquant_eeelim_tsublax_stest ----
(* R1 attack "TsubLax": H is of the form [][A]_z, but A is a temporal
   formula; tlapm's parser accepts it (SANY does not).  H says "after any
   step that changes z, every later step changes y": it is not invariant
   under stuttering.
   The theorem is false: take z changing at the first step and y changing
   at every step.  H and <><<TRUE>>_z hold, and \EE x : E(x) is valid
   (insert a stuttering step after each step and let x change there). *)
EXTENDS TLAPS
VARIABLES y, z
St   == y' = y
H    == [][ []~St ]_z
E(x) == [][~(x' = x) => St]_x /\ []<><<~(x' = x)>>_x

THEOREM ASSUME H, <><<TRUE>>_z, \EE x : E(x) PROVE FALSE
<1>1. ASSUME NEW VARIABLE x, E(x) PROVE FALSE
  BY <1>1, PTL DEF H, E
<1> QED BY <1>1, EEElim
====
sany-rejects: [] followed by action not of form [A]_v
