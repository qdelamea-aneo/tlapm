---- MODULE nested_sequent_new_variable_tquant_ptl_stest ----

\* T is false in a behavior where v = 0 forever (take x = v).  The lemma
\* is valid: its assumption fails for a variable v that is not always 0.
\*
\* PTL dropped the declaration NEW VARIABLE v of the assumption of the
\* lemma, and identified its v with the variable v of the theorem.

EXTENDS TLAPS

LEMMA L == ASSUME ASSUME NEW VARIABLE v PROVE \EE x : [](x = v /\ x = 0)
           PROVE FALSE
OMITTED

THEOREM T == ASSUME NEW VARIABLE v PROVE ~(\EE x : [](x = v /\ x = 0))
BY L, PTL

====
