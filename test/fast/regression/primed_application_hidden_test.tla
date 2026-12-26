---- MODULE primed_application_hidden_test ----

\* The hidden definition of E contains the prime of the application of an
\* operator with two arguments.

VARIABLE x

D(z, w) == x = z \/ x = w
E == D(1, 2)'

THEOREM E \/ x # x => E
OBVIOUS

=====================================================
stderr: All 1 obligation proved
