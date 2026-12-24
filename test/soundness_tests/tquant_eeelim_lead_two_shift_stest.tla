---- MODULE tquant_eeelim_lead_two_shift_stest ----
(* Two hypotheses in front of two variables of the fact <1>1, whose other
   hypotheses and conclusion are about z and w.  The goal is the same
   statement about y and u, which the fact does not say.
   The theorem is false: z always 0, w always 1 (the assumptions), y
   always 5 and u always 6.  \EE a, b : [](a = y) /\ [](b = u) holds and
   [](y = 0) does not. *)
EXTENDS TLAPS
VARIABLES y, u, z, w

THEOREM ASSUME [](z = 0), [](w = 1)
        PROVE  (\EE a, b : [](a = y) /\ [](b = u)) => [](y = 0) /\ [](u = 1)
<1>1. ASSUME [](z = 0), [](w = 1), NEW VARIABLE a, NEW VARIABLE b,
             [](a = z), [](b = w)
      PROVE  [](z = 0) /\ [](w = 1)
  BY <1>1
<1> QED BY <1>1, EEElim
====
