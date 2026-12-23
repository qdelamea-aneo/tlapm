---- MODULE tquant_eeelim_arity_stest ----
(* The quantifier binds two variables, the fact declares one.
   The fact <1>1 is valid.  The theorem is false: \EE x1, x2 : x1 # x2 is
   true for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (\EE x1, x2 : x1 # x2) => FALSE
<1>1. ASSUME NEW VARIABLE x, x # x PROVE FALSE
  BY <1>1
<1> QED BY <1>1, EEElim
====
