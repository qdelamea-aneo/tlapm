---- MODULE coalesce_fair_action_isa_stest ----

\* Let x and y start equal, let every step change x and set z to the
\* value of x, and let y differ from x after the first state.  Then
\* SF_x(z' = x) holds, and SF_x(z' = y) does not: its action is always
\* enabled and never taken.
\*
\* A fairness formula was not coalesced for the first-order back-ends.
\* Isabelle got it as a term sf(x, z#prime = x), in which the equality
\* x = y of the current values allows replacing x by y.

EXTENDS TLAPS

VARIABLES x, y, z

THEOREM ASSUME x = y, SF_x(z' = x) PROVE SF_x(z' = y)
BY Isa

====
