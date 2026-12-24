---- MODULE theorem_cited_in_own_proof_time_stest ----

\* Inside its own proof, a theorem is not a fact.  Citing it needs a proof from
\* the assumptions of the step, here A, so it holds now, but not always.
\* The theorem is false for y = 1, 0, 1, 0, ...: A is false now, but true at
\* the next state.

EXTENDS TLAPS

VARIABLE y

A == y = 0 /\ []<>(y = 0) /\ []<>~(y = 0)

THEOREM T == A \/ []~A
<1>1. ~A
  <2>1. SUFFICES ASSUME A PROVE FALSE
    OBVIOUS
  <2> QED
    BY <2>1, T, PTL DEF A
<1> QED
  BY <1>1, PTL

====
