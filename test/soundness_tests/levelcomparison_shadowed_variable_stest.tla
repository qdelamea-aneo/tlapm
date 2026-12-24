------------- MODULE levelcomparison_shadowed_variable_stest --------------

\* The assumption is about the variable x of the module, and the conclusion
\* about the new x.  The theorem is false.

EXTENDS TLAPS

VARIABLE x
D == x = 0

THEOREM Bad == ASSUME x = 0, NEW VARIABLE x PROVE x = 0
<1>1. ASSUME NEW CONSTANT e PROVE D
    BY DEF D
<1> QED
    BY <1>1, LevelComparison DEF D

============================================================
sany-rejects: Multiply-defined symbol 'x'
