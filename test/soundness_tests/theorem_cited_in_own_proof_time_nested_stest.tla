---- MODULE theorem_cited_in_own_proof_time_nested_stest ----

\* The citation of theorem T is three steps deep in its own proof, and is used
\* to prove []T from an assumption about the current state.
\* The theorem is false for y = 1, 0, 1, 0, ...: A is false now, but true at
\* the next state.

EXTENDS TLAPS

VARIABLE y

A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)

THEOREM T == A \/ []~A
<1>1. ~A
  <2>1. ASSUME A PROVE FALSE
    <3>1. []T
      BY <2>1, T, PTL
    <3> QED
      BY <2>1, <3>1, PTL DEF A
  <2> QED
    BY <2>1
<1> QED
  BY <1>1, PTL

====
