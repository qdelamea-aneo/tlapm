---- MODULE theorem_cited_in_own_proof_time_case_stest ----

\* Theorem T is cited in the scope of a CASE step of its own proof.
\* The theorem is false for y = 1, 0, 1, 0, ...: A is false now, but true at
\* the next state.

EXTENDS TLAPS

VARIABLE y

A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)

THEOREM T == A \/ []~A
<1>1. ASSUME A PROVE FALSE
  <2>1. CASE y = 0
    BY <1>1, T, PTL DEF A
  <2> QED
    BY <1>1, <2>1 DEF A
<1> QED
  BY <1>1, PTL

====
sany-rejects: Non-constant CASE for temporal goal.
