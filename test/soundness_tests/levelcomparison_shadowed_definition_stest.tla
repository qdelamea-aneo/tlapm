------------- MODULE levelcomparison_shadowed_definition_stest --------------

\* The P of <1>1 is 1, and the P of <1>2 is 2.

EXTENDS TLAPS

THEOREM FALSE
<1> DEFINE P == 1
<1>1. ASSUME NEW CONSTANT c PROVE P = 1 /\ c = c
    BY DEF P
<1> HIDE DEF P
<1> DEFINE P == 2
<1> HIDE DEF P
<1>2. ASSUME NEW CONSTANT d PROVE P = 1 /\ d = d
    BY <1>1, LevelComparison
<1>3. P = 1
    BY <1>2
<1> QED
    BY <1>3 DEF P

============================================================
sany-rejects: Operator P already defined or declared
