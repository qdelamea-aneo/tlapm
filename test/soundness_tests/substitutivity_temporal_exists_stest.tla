------------- MODULE substitutivity_temporal_exists_stest --------------

\* \EE may add stuttering steps, so the primed argument y' in Q(y') does
\* not denote the value of y in the second state of the given behavior.
\* The theorem is false for the behavior where y is 1 and then 0 forever.
\* Then y' = 0 holds, and Q(y') is \EE x : y' = 1 /\ x = x, which holds
\* for the stuttering-equivalent behavior 1, 1, 0, 0, ...  But Q(0) is
\* \EE x : 0 = 1 /\ x = x, which is false.

EXTENDS TLAPS

VARIABLE y

Q(a) == \EE x : a = 1 /\ x = x

THEOREM ASSUME y' = 0, Q(y') PROVE Q(0)
BY SMT

============================================================
