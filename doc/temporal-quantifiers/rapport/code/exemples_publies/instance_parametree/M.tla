---- MODULE M ----
EXTENDS TLAPS, Integers
VARIABLES x, h
Spec == x = 0 /\ h = 0 /\ [][x' = x + 1 /\ h' = h + 1]_<<x, h>>
THEOREM L == Spec => [](x = h)
<1>1. Spec => x = h BY DEF Spec
<1>2. x = h /\ [x' = x + 1 /\ h' = h + 1]_<<x, h>> => (x = h)' OBVIOUS
<1>. QED BY <1>1, <1>2, PTL DEF Spec
====
