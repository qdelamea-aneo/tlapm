---- MODULE Cache ----
EXTENDS TLAPS
VARIABLE y

Applique(op(_), a) == op(a)
D == y

THEOREM Fixe == D' = D
  BY DEF Applique
====
