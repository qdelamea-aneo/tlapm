------------- MODULE levelcomparison_capture_stest --------------

\* The lemma holds for every constant c, but not for the x bound by the \E
\* of the theorem: \E x : x # x is false.

EXTENDS TLAPS

LEMMA L == ASSUME NEW CONSTANT c PROVE \E x : x # c
<1>1. {c} # c \/ {} # c
    BY {c} # {}
<1> QED
    BY <1>1

THEOREM \E x : x # x
BY L, LevelComparison

============================================================
