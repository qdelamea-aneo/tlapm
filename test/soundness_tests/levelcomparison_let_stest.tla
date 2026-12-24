------------- MODULE levelcomparison_let_stest --------------

\* The definitions of b differ: it is a in the assumption, and the constant d
\* in the conclusion.  The theorem is false.

EXTENDS TLAPS

THEOREM ASSUME ASSUME NEW CONSTANT c PROVE LET a == 1 b == a IN b = 1,
               NEW CONSTANT e,
               NEW CONSTANT d
        PROVE  LET a == 1 b == d IN b = 1
BY LevelComparison

============================================================
