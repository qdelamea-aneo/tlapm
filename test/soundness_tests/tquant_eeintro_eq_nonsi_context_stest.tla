---- MODULE tquant_eeintro_eq_nonsi_context_stest ----
(* R1 attack "NonSIBody" (state function witness).  The fact <1>1 is
   proved under the assumption A, which contains a temporal quantifier
   with an action-level body: the meaning of such an assumption is not
   independent of the variable x declared by the fact.
   The theorem is false (with the semantics of \EE that the rules assume)
   for a behavior whose first step changes only the variable named x and
   whose second step changes y. *)
EXTENDS TLAPS
VARIABLES v, y
A == ~ \EE q : (y' # y)

THEOREM ASSUME A PROVE \EE x : [](x = 0) /\ A
<1>1. ASSUME NEW VARIABLE x, [](x = 0) PROVE [](x = 0) /\ A
  BY <1>1, PTL
<1> QED BY <1>1, EEIntro
====
