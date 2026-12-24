------------- MODULE levelcomparison_case_second_arm_stest --------------

\* The CASE of the conclusion is 3, so it does not equal 2.  Only the second
\* arm differs from the CASE of the lemma.  The theorem is false.

EXTENDS TLAPS

THEOREM (CASE FALSE -> 1 [] TRUE -> 3) = 2
<1>1. ASSUME NEW CONSTANT c PROVE (CASE FALSE -> 1 [] TRUE -> 2) = 2
    OBVIOUS
<1> QED
    BY <1>1, LevelComparison

============================================================
