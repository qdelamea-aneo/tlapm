---- MODULE box_closure_temporal_quantifier_test ----

\* \EE and \AA preserve closure under suffixes: assumptions of these forms
\* hold in all later states too.

EXTENDS TLAPS

VARIABLE y

THEOREM ASSUME \EE x : [](x = y /\ y = 0)
        PROVE  [](\EE x : [](x = y /\ y = 0))
BY PTL

THEOREM ASSUME \AA x : [](x = x /\ y = 0)
        PROVE  [](\AA x : [](x = x /\ y = 0))
BY PTL

THEOREM ASSUME ~\EE x : <>(x = y /\ y = 0)
        PROVE  []~\EE x : <>(x = y /\ y = 0)
BY PTL

THEOREM ASSUME ~\AA x : <>(x = y /\ y = 0)
        PROVE  []~\AA x : <>(x = y /\ y = 0)
BY PTL

====
