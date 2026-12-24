---- MODULE coalesce_fair_primed_isa_stest ----

\* Let x be 0, 1, 0, 1, ..., let z equal x in every state, and let y be
\* 0, 1, 5, 5, ...  Then x and y are equal in the first two states,
\* WF_z(z' = x') holds, every step being a step of its action, and
\* WF_z(z' = y') does not hold: its action is always enabled and never
\* taken after the first step.
\*
\* A fairness formula was not coalesced for the first-order back-ends.
\* Isabelle got it as a term wf(z, z#prime = x#prime), in which the
\* equality x' = y' of the current step allows replacing x' by y'.

EXTENDS TLAPS

VARIABLES x, y, z

THEOREM ASSUME x = y, x' = y', WF_z(z' = x') PROVE WF_z(z' = y')
BY Isa

====
