---- MODULE Cache ----
EXTENDS TLAPS
VARIABLES x, y

D(a) == LET L(w) == x' = a IN L(a')

THEOREM ASSUME x = y PROVE D(x) = D(y)
  OBVIOUS
====
