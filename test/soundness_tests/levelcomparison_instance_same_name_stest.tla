------------- MODULE levelcomparison_instance_same_name_stest --------------

\* I!T states that the constant c of this module equals I!D, whatever the
\* constant declared in the lemma T.  That one is named c too, but it does not
\* occur in the conclusion of T, so the lemma Bad does not follow from I!T.

EXTENDS TLAPS

---- MODULE M ----
CONSTANT k
D == k
LEMMA T == ASSUME NEW CONSTANT c PROVE k = D
BY DEF D
==================

CONSTANT c
I == INSTANCE M WITH k <- c

LEMMA Bad == ASSUME NEW CONSTANT d PROVE d = I!D
BY I!T, LevelComparison

THEOREM FALSE
<1>1. 1 = I!D
    BY Bad
<1>2. 2 = I!D
    BY Bad
<1>3. 1 = 2
    BY <1>1, <1>2
<1> QED
    BY <1>3

============================================================
