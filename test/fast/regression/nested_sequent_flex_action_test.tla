---- MODULE nested_sequent_flex_action_test ----

\* A lemma about a variable that contains no temporal formula is read
\* by the first-order back-ends as a statement about all values of the
\* variable in the current state, and for SMT also in the next state.

EXTENDS TLAPS

CONSTANT Next(_, _)

LEMMA Step == ASSUME NEW VARIABLE x, Next(x, x') PROVE x' # x
OMITTED

THEOREM ASSUME NEW VARIABLE y, Next(y, y') PROVE y' # y
BY ONLY Step, Next(y, y'), SMT

LEMMA State == ASSUME NEW VARIABLE x, Next(x, x) PROVE x = 0
OMITTED

THEOREM ASSUME NEW VARIABLE y, Next(y, y) PROVE y = 0
BY ONLY State, Next(y, y), SMT

THEOREM ASSUME NEW VARIABLE y, Next(y, y) PROVE y = 0
BY ONLY State, Next(y, y), Zenon

THEOREM ASSUME NEW VARIABLE y, Next(y, y) PROVE y = 0
BY ONLY State, Next(y, y), Isa

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
