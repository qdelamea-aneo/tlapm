------------- MODULE levelcomparison_shadowed_constant_stest --------------

\* The definition D is about the constant c of the module.  The step <1>1
\* declares another c, which does not occur in D.  The theorem Bad is false.

EXTENDS TLAPS

CONSTANT c
AXIOM CZ == c = 0
D == c = 0

THEOREM Bad == ASSUME NEW CONSTANT d PROVE d = 0
<1>1. ASSUME NEW CONSTANT c PROVE D
    BY CZ DEF D
<1> QED
    BY <1>1, LevelComparison DEF D

THEOREM FALSE
<1>1. 1 = 0
    BY Bad
<1> QED
    BY <1>1

============================================================
sany-rejects: Multiply-defined symbol 'c'
