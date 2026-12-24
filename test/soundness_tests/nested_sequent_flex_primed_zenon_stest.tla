---- MODULE nested_sequent_flex_primed_zenon_stest ----

\* The lemma is valid: no constant c equals x' for every variable x, so
\* its assumption never holds.  The theorem FALSE does not follow.
\*
\* The assumption of the lemma was given to Zenon as
\*   \A x : x#prime = c
\* where x#prime, the symbol for x', is free.  The fact
\*   \A c : (\A x : x#prime = c) => FALSE
\* was then used with x#prime for c.  The variable x' has to be bound
\* where x is bound: left free, it makes an instance of the sequent,
\* which is a stronger formula where the sequent is an assumption.

EXTENDS TLAPS

LEMMA F == ASSUME NEW c, ASSUME NEW VARIABLE x PROVE x' = c PROVE FALSE
OMITTED

THEOREM FALSE
BY F, Zenon

====
