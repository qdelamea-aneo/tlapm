---- MODULE ParN ----
EXTENDS TLAPS, Integers
VARIABLE x
I(c) == INSTANCE N
THEOREM T3 == I(1)!Spec => [](x = 1)
BY I(1)!L, PTL
THEOREM T4 == ASSUME I(1)!Spec PROVE [](x = 1)
<1>1. [](x = 1)
  BY I(1)!L, PTL
<1>. QED BY <1>1
====
