---- MODULE coalesce_fair_test ----

\* A fairness formula is one symbol for the first-order back-ends, with
\* the constants that occur in it as arguments.  So it can be used as a
\* proposition, equal constants can be exchanged in it, and a quantified
\* fact about it can be instantiated by a constant.

EXTENDS TLAPS

VARIABLES x, z

THEOREM ASSUME WF_z(z' = x), WF_z(z' = x) => SF_x(x' = z)
        PROVE  SF_x(x' = z)
BY Zenon

THEOREM ASSUME WF_z(z' = x), WF_z(z' = x) => SF_x(x' = z)
        PROVE  SF_x(x' = z)
BY Isa

THEOREM ASSUME WF_z(z' = x), WF_z(z' = x) => SF_x(x' = z)
        PROVE  SF_x(x' = z)
BY SMT

THEOREM ASSUME NEW c, NEW d, c = d, WF_z(z' = c) PROVE WF_z(z' = d)
BY Zenon

THEOREM ASSUME NEW c, NEW d, c = d, WF_z(z' = c) PROVE WF_z(z' = d)
BY Isa

THEOREM ASSUME NEW c, NEW d, c = d, WF_z(z' = c) PROVE WF_z(z' = d)
BY SMT

THEOREM ASSUME NEW c, \A a : SF_z(z' = a) PROVE SF_z(z' = c)
BY Zenon

THEOREM ASSUME NEW c, \A a : SF_z(z' = a) PROVE SF_z(z' = c)
BY Isa

THEOREM ASSUME NEW c, \A a : SF_z(z' = a) PROVE SF_z(z' = c)
BY SMT

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
