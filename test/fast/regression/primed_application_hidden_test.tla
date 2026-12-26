---- MODULE primed_application_hidden_test ----

\* The hidden definition of E contains the prime of the application of an
\* operator with two arguments.

VARIABLE x
CONSTANT G(_)

D(z, w) == x = z \/ x = w
E == D(1, 2)'

THEOREM E \/ x # x => E
OBVIOUS

THEOREM G(E) => G(E) \/ x = 3
OBVIOUS

THEOREM G(ENABLED E) => G(ENABLED E) \/ x = 3
OBVIOUS

THEOREM ASSUME NEW c \in {E} PROVE G([](c = 1)) => G([](c = 1)) \/ x = 3
OBVIOUS

=====================================================
stderr: All 4 obligations proved
