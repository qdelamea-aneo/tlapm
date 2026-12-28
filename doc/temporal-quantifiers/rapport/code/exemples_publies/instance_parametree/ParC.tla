---- MODULE ParC ----
EXTENDS TLAPS, Integers
VARIABLES x, y
I(h) == INSTANCE M
THEOREM T3 == I(y)!Spec => [](x = y)
BY I(y)!L, PTL
====
