---- MODULE nested_sequent_flex_primed_assumption_isa_stest ----

\* The lemma is valid: its assumption says that no variable x has
\* x' = c, which is false.  The theorem FALSE does not follow.
\*
\* The symbol for x' was free in the assumption of the lemma, which
\* was given to Isabelle as \A x : x#prime = c => FALSE.  It holds
\* for a constant c that differs from x#prime.

EXTENDS TLAPS

LEMMA L == ASSUME NEW c, ASSUME NEW VARIABLE x, x' = c PROVE FALSE
           PROVE FALSE
OMITTED

THEOREM FALSE
BY L, Isa

====
