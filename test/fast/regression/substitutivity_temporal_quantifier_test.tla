---- MODULE substitutivity_temporal_quantifier_test ----

\* Constants can be substituted in the scope of \EE and \AA.

EXTENDS TLAPS

Q(a) == \EE x : [](x = a)
R(a) == \AA x : <>(x # a)

THEOREM ASSUME NEW CONSTANT c, NEW CONSTANT d, c = d, Q(c)
        PROVE  Q(d)
OBVIOUS

THEOREM ASSUME NEW CONSTANT c, NEW CONSTANT d, c = d, R(c)
        PROVE  R(d)
OBVIOUS

====
