------------- MODULE substitutivity_temporal_forall_stest --------------

\* \AA ranges over behaviors with added stuttering steps, so the primed
\* argument y' in Q(y') does not denote the value of y in the second state
\* of the given behavior.  The theorem is false for the behavior where y is
\* 1 and then 0 forever.  Then y' = 0 and Q(0) hold, but Q(y') is
\* \AA x : y' # 1 \/ x # x, which fails for the stuttering-equivalent
\* behavior 1, 1, 0, 0, ...

EXTENDS TLAPS

VARIABLE y

Q(a) == \AA x : a # 1 \/ x # x

THEOREM ASSUME y' = 0, Q(0) PROVE Q(y')
BY SMT

============================================================
