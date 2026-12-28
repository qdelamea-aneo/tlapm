----------------------------- MODULE TrouInstance -----------------------------
(* An operator that looks at the next state, given to a constant module.      *)
EXTENDS TLAPS, Integers
---- MODULE Congruence ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====
---- MODULE Two ----
EXTENDS TLAPS, Integers
VARIABLES x, y
F(u) == LET t == u IN ENABLED (x' = 0 /\ t' = 1)
J == INSTANCE Congruence WITH a <- x, b <- y, F <- F
THEOREM T == x # y
<1>1. x = y => F(x) = F(y)   BY J!L
<1>2. ~F(x) /\ F(y)          BY ExpandENABLED DEF F
<1>. QED BY <1>1, <1>2
====
VARIABLE z
N == INSTANCE Two WITH x <- z, y <- z
THEOREM FALSE
BY N!T
================================================================================
