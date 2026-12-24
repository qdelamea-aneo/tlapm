---- MODULE nested_sequent_flex_primed_goal_isa_stest ----

\* The lemma is valid: for every constant c some variable x has
\* x' = c, so its assumption never holds.  The theorem is false: a
\* variable can change.
\*
\* The symbol for x' was free in the assumption of the lemma, which
\* was given to Isabelle as \A x : x#prime # c.  The lemma then says
\* that x#prime equals every constant c, hence that all values are
\* equal.

EXTENDS TLAPS

LEMMA F == ASSUME NEW c, ASSUME NEW VARIABLE x PROVE x' # c PROVE FALSE
OMITTED

THEOREM ASSUME NEW VARIABLE y PROVE y' = y
BY F, Isa

====
