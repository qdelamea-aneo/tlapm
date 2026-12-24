---- MODULE tquant_eeelim_lead_shift_stest ----
(* The fact <1>1 has a hypothesis in front of the declaration of its
   variable; its other hypothesis and its conclusion are about z, not
   about y.  (The leading hypothesis takes a place in the numbering of the
   hypotheses of the fact: a checker that forgot it when it moves the rest
   of the fact to the context of the obligation would read z as y.)
   The theorem is false: z always 0, y always 1.  The assumption holds,
   \EE x : [](x = y) holds (x is y), and [](y = 0) does not. *)
EXTENDS TLAPS
VARIABLES y, z

THEOREM ASSUME [](z = 0) PROVE (\EE x : [](x = y)) => [](y = 0)
<1>1. ASSUME [](z = 0), NEW VARIABLE x, [](x = z) PROVE [](z = 0)
  BY <1>1
<1> QED BY <1>1, EEElim
====
