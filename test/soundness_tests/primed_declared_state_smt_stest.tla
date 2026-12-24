---- MODULE primed_declared_state_smt_stest ----

\* The theorem is false when P is a variable that changes from 1 to
\* another value.
\*
\* The symbol that the SMT back-end uses for P', where P is a declared
\* state operator, must not be the symbol for P.

EXTENDS TLAPS

THEOREM ASSUME NEW STATE P, P = 1 PROVE P' = 1
BY SMT

====
