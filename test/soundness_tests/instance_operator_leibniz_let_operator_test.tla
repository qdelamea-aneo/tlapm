---- MODULE instance_operator_leibniz_let_operator_test ----

\* As instance_operator_leibniz_let_test: the prime is in the body of an
\* operator with a parameter that a LET defines.
---- MODULE M ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====

VARIABLES x, y

J == INSTANCE M WITH a <- x, b <- y, F <- LAMBDA u : LET t(v, w) == <<v, w'>> IN t(1, u)

THEOREM x = y => <<1, x'>> = <<1, y'>>
BY J!L

====
result: 3
stderr: Error in instantiating module 'M': A non-Leibniz operator substituted for 'F'
