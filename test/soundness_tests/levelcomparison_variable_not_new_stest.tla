------------- MODULE levelcomparison_variable_not_new_stest --------------

\* The lemma is about a variable different from the one in D.  The theorem
\* is about the variable in D, which cannot be 1 and 2 in the next state.

EXTENDS TLAPS

VARIABLE x
D == x

LEMMA L == ASSUME NEW VARIABLE x PROVE ENABLED (x' = 1 /\ D' = 2)
BY ExpandENABLED DEF D

THEOREM ENABLED (x' = 1 /\ D' = 2)
BY L, LevelComparison

============================================================
sany-rejects: Multiply-defined symbol 'x'
