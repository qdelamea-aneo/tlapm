------------- MODULE substitutivity_temporal_nested_stest --------------

\* The same as substitutivity_temporal_exists_stest, with the parameter
\* passed through another operator.  The theorem is false for the behavior
\* where y is 1 and then 0 forever.

EXTENDS TLAPS

VARIABLE y

IsOne(a) == a = 1
Q(a) == \EE x : IsOne(a) /\ x = x
R(a) == Q(a)

THEOREM ASSUME y' = 0, R(y') PROVE R(0)
BY SMT

============================================================
