---- MODULE primed_declared_state_smt_test ----

\* The value in the next state of a declared state operator without
\* arguments is a symbol of its own for the SMT back-end.  Looking for
\* the declaration of a primed variable of that name raised an
\* exception.

EXTENDS TLAPS

THEOREM ASSUME NEW STATE P, P' = 1 PROVE P' = 1
BY SMT

THEOREM ASSUME NEW ACTION A, NEW STATE P, A => P' = 1, A PROVE P' = 1
BY SMT

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
