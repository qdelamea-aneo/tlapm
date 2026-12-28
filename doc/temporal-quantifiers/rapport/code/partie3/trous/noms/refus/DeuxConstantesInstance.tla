---- MODULE DeuxConstantesInstance ----
EXTENDS TLAPS
I == INSTANCE Tous WITH c <- 1
THEOREM I!P = 1
BY DEF I!P
====
