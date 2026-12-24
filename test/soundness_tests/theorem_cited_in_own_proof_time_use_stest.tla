---- MODULE theorem_cited_in_own_proof_time_use_stest ----

\* Theorem T is cited by a USE step of its own proof.
\* The theorem is false for y = 1, 0, 1, 0, ...: A is false now, but true at
\* the next state.

EXTENDS TLAPS

VARIABLE y

A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)

THEOREM T == A \/ []~A
<1>1. ASSUME A PROVE FALSE
  <2> USE <1>1, T
  <2> QED
    BY PTL DEF A
<1> QED
  BY <1>1, PTL

====
