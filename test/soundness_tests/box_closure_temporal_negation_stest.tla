------------- MODULE box_closure_temporal_negation_stest --------------

\* The assumption is equivalent to <>(y # 0).  The theorem is false for a
\* behavior where y is 1 and then 0 forever: the assumption does not hold
\* in the second state.

EXTENDS TLAPS

VARIABLE y

THEOREM ASSUME ~\EE x : [](x = y /\ y = 0)
        PROVE  []~\EE x : [](x = y /\ y = 0)
BY PTL

============================================================
