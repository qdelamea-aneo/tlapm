---- MODULE tquant_eeelim_lead_constant_stest ----
(* The fact <1>1 declares a CONSTANT before its variable.  It is valid: a
   constant that is 0 is always 0.  It says nothing about the variable z;
   a checker that took the declared constant for something of the context
   (here z, the nearest declaration) would prove the theorem.
   The theorem is false: z = 0 in the first state and 1 afterwards. *)
EXTENDS TLAPS
VARIABLE z

THEOREM ASSUME z = 0 PROVE (\EE x : [](x = x)) => [](z = 0)
<1>1. ASSUME NEW n, NEW VARIABLE x, [](x = x), n = 0 PROVE [](n = 0)
  OMITTED  \* valid: a constant that is 0 is always 0
<1> QED BY <1>1, EEElim
====
