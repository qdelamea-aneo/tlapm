------------- MODULE box_closure_temporal_negated_forall_stest --------------

\* The assumption is equivalent to <>(y # 0).  The theorem is false for a
\* behavior where y is 1 and then 0 forever: the assumption does not hold
\* in the second state.

EXTENDS TLAPS

VARIABLE y

THEOREM ASSUME ~\AA x : [](x = x /\ y = 0)
        PROVE  []~\AA x : [](x = x /\ y = 0)
BY PTL

============================================================
