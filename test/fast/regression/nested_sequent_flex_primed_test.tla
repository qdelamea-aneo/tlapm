---- MODULE nested_sequent_flex_primed_test ----

\* A lemma about the value of a variable in the next state is read by
\* the first-order back-ends as a statement about all values of the
\* variable in the current state and in the next state.  It applies to
\* a variable of the same name and to a variable of another name.

EXTENDS TLAPS

CONSTANTS P(_), Q(_)

LEMMA L == ASSUME NEW VARIABLE v, P(v') PROVE Q(v')
OMITTED

THEOREM ASSUME NEW VARIABLE v, P(v') PROVE Q(v')
BY L, Zenon

THEOREM ASSUME NEW VARIABLE w, P(w') PROVE Q(w')
BY L, Zenon

THEOREM ASSUME NEW VARIABLE v, P(v') PROVE Q(v')
BY L, Isa

THEOREM ASSUME NEW VARIABLE w, P(w') PROVE Q(w')
BY L, Isa

THEOREM ASSUME NEW VARIABLE v, P(v') PROVE Q(v')
BY L, SMT

THEOREM ASSUME NEW VARIABLE w, P(w') PROVE Q(w')
BY L, SMT

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
