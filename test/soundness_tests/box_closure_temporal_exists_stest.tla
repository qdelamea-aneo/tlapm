------------- MODULE box_closure_temporal_exists_stest --------------

\* The assumption holds now, but it is not of the form \EE x : []F, so it
\* need not hold later.  The theorem is false for a behavior where y is 0
\* and then 1 forever.

EXTENDS TLAPS

VARIABLE y

THEOREM ASSUME \EE x : x = y /\ y = 0
        PROVE  [](\EE x : x = y /\ y = 0)
BY PTL

============================================================
