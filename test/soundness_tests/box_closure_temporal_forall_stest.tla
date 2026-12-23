------------- MODULE box_closure_temporal_forall_stest --------------

\* The assumption holds now, but it is not of the form \AA x : []F, so it
\* need not hold later.  The theorem is false for a behavior where y is 0
\* and then 1 forever.

EXTENDS TLAPS

VARIABLE y

THEOREM ASSUME \AA x : x = x /\ y = 0
        PROVE  [](\AA x : x = x /\ y = 0)
BY PTL

============================================================
