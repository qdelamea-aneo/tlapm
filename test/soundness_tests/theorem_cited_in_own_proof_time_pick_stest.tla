---- MODULE theorem_cited_in_own_proof_time_pick_stest ----

\* Theorem T is cited after a PICK step of its own proof.
\* The theorem is false for y = 1, 0, 1, 0, ...: A is false now, but true at
\* the next state.

EXTENDS TLAPS

VARIABLE y

A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)

THEOREM T == A \/ []~A
<1>1. ASSUME A PROVE FALSE
  <2>1. PICK k : k = 0 /\ A
    BY <1>1
  <2> QED
    BY <2>1, T, PTL DEF A
<1> QED
  BY <1>1, PTL

====
