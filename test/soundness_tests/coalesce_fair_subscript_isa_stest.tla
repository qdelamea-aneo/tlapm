---- MODULE coalesce_fair_subscript_isa_stest ----

\* Let x and y start equal, let every step change x and set z to 1, and
\* let y never change.  Then WF_x(z' = 1) holds, and WF_y(z' = 1) does
\* not: its action is always enabled and never taken.
\*
\* A fairness formula was not coalesced for the first-order back-ends.
\* Isabelle got it as a term wf(x, ...), in which the equality x = y of
\* the current values allows replacing x by y.

EXTENDS TLAPS

VARIABLES x, y, z

THEOREM ASSUME x = y, WF_x(z' = 1) PROVE WF_y(z' = 1)
BY Isa

====
