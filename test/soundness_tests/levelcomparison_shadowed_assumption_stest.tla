------------- MODULE levelcomparison_shadowed_assumption_stest --------------

\* The conclusion of the nested sequent is about the first c, and the
\* conclusion of the theorem about the second one.  The theorem is false.

EXTENDS TLAPS

THEOREM ASSUME NEW CONSTANT c,
               c = 0,
               ASSUME NEW CONSTANT d PROVE c = 0,
               NEW CONSTANT c
        PROVE  c = 0
BY LevelComparison

============================================================
sany-rejects: hidden identifier
