---- MODULE instance_operator_leibniz_let_enabled_test ----

\* As instance_operator_leibniz_let_test, with ENABLED.  F(x) is
\* ENABLED (x' = 0 /\ x' = 1), that is FALSE, and F(y) is TRUE, also when
\* x = y.  The theorem x # y of B is false, and its instance is FALSE.
EXTENDS TLAPS, Integers

---- MODULE A ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====

---- MODULE B ----
EXTENDS TLAPS, Integers
VARIABLES x, y
F(u) == LET t == u IN ENABLED (x' = 0 /\ t' = 1)
J == INSTANCE A WITH a <- x, b <- y, F <- F
THEOREM T == x # y
<1>1. x = y => F(x) = F(y)
  BY J!L
<1>2. ~F(x) /\ F(y)
  BY ExpandENABLED DEF F
<1> QED
  BY <1>1, <1>2
====

VARIABLE z
N == INSTANCE B WITH x <- z, y <- z

THEOREM FALSE
BY N!T

====
result: 3
stderr: Error in instantiating module 'A': A non-Leibniz operator substituted for 'F'
