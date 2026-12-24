---- MODULE coalesce_fair_forall_isa_stest ----

\* The assumption says WF_z(z' = a) for the value a that x has in the
\* first state.  Let x be 1, 2, 2, ... and let z be 0, 1, 0, 1, ...
\* Then WF_z(z' = 1) holds: a step that changes z and sets it to 1 is
\* taken infinitely often.  And WF_z(z' = x) does not hold: from the
\* second state on its action is enabled, because z differs from 2, and
\* it is never taken.
\*
\* A fairness formula was not coalesced for the first-order back-ends.
\* Isabelle got it as a term wf(z, z#prime = a), in which the bound
\* variable a is replaced by x.

EXTENDS TLAPS

VARIABLES x, z

THEOREM ASSUME \A a : a = x => WF_z(z' = a) PROVE WF_z(z' = x)
BY Isa

====
