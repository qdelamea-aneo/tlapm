---- MODULE instance_operator_leibniz_let_test ----

\* As instance_operator_leibniz_test, with the parameter hidden behind a LET:
\* in  LET t == u IN t'  the identifier u is not under the prime, but its value
\* is.  The theorem is false for a step from x = y = 0 to x = 0, y = 1.
---- MODULE M ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====

VARIABLES x, y

J == INSTANCE M WITH a <- x, b <- y, F <- LAMBDA u : LET t == u IN t'

THEOREM x = y => x' = y'
BY J!L

====
result: 3
stderr: Error in instantiating module 'M': A non-Leibniz operator substituted for 'F'
