---- MODULE nested_sequent_flex_primed_state_isa_stest ----

\* The lemma is valid: for a variable x that equals d, the value of x'
\* is arbitrary, so that the assumption of the lemma never holds.  The
\* theorem FALSE does not follow.
\*
\* The symbol for x' was free in the assumption of the lemma, which
\* was given to Isabelle as \A x : x = d => x#prime = c.  It holds
\* for c equal to x#prime.

EXTENDS TLAPS

LEMMA L == ASSUME NEW c, NEW d,
                  ASSUME NEW VARIABLE x, x = d PROVE x' = c
           PROVE FALSE
OMITTED

THEOREM FALSE
BY L, Isa

====
