---- MODULE N ----
EXTENDS TLAPS, Integers
CONSTANT c
VARIABLE x
Spec == x = c /\ [][x' = c]_x
THEOREM L == Spec => [](x = c)
<1>1. Spec => x = c BY DEF Spec
<1>2. x = c /\ [x' = c]_x => (x = c)' OBVIOUS
<1>. QED BY <1>1, <1>2, PTL DEF Spec
====
