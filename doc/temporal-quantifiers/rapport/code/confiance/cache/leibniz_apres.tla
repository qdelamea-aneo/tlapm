---- MODULE Cache ----
EXTENDS TLAPS
VARIABLES x, y

D(a) == a' = 1

THEOREM ASSUME x = y PROVE D(x) = D(y)
  OBVIOUS
====
