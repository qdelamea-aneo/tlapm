---- MODULE coalesce_tquant_fol_test ----

\* The first-order back-ends see a formula \EE or \AA as an opaque
\* proposition, whose parameters are the constants that occur in it:
\* an assumption \EE does not prevent them from proving an obligation,
\* and they can reason propositionally with such formulas.

EXTENDS TLAPS

VARIABLE y

THEOREM ASSUME \EE h : [](h = y), y = 1 PROVE {y} = {1}
BY SMT

THEOREM ASSUME \EE h : [](h = y), y = 1 PROVE {y} = {1}
BY Zenon

THEOREM ASSUME \EE h : [](h = y), y = 1 PROVE {y} = {1}
BY Isa

THEOREM ASSUME y = 1 \/ \EE h : [](h = y), y # 1
        PROVE  \EE k : [](k = y)
BY SMT

THEOREM ASSUME y = 1 \/ \EE h : [](h = y), y # 1
        PROVE  \EE k : [](k = y)
BY Zenon

THEOREM ASSUME y = 1 \/ \EE h : [](h = y), y # 1
        PROVE  \EE k : [](k = y)
BY Isa

\* A constant is a parameter of the proposition.
THEOREM ASSUME NEW c, NEW d, c = d, \EE h : [](h = <<y, c>>)
        PROVE  \EE k : [](k = <<y, d>>)
BY SMT

THEOREM ASSUME NEW S, \A c \in S : \AA h : <>(h = c)
        PROVE  \A d \in S : \AA k : <>(k = d)
BY Zenon

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
