---- MODULE coalesce_fair_value_isa_stest ----

\* Let x be 1, 2, 2, ... and z be 0, 2, 2, ...  Then WF_z(z' = x) holds:
\* once z = x = 2, no step that satisfies z' = x changes z.  And
\* WF_z(z' = 1) does not hold: its action is always enabled and never
\* taken.
\*
\* A fairness formula was not coalesced for the first-order back-ends.
\* Isabelle got it as a term wf(z, z#prime = x), in which the equality
\* x = 1 of the current state allows replacing x by 1.

EXTENDS TLAPS

VARIABLES x, z

THEOREM x = 1 => (WF_z(z' = x) => WF_z(z' = 1))
BY Isa

====
