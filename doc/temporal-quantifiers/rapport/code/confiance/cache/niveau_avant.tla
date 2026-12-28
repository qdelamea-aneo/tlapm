---- MODULE Cache ----
EXTENDS TLAPS
VARIABLE y

Applique(op(_), a) == op(a)
D == Applique(LAMBDA u : 0, y)

THEOREM Fixe == D' = D
  BY DEF Applique
====
