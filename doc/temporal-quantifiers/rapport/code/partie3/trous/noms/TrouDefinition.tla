---- MODULE TrouDefinition ----
EXTENDS Constante, TLAPS
D == <<c>>
---- MODULE Detail ----
EXTENDS Constante
E == D
====
J == INSTANCE Detail WITH c <- 2
THEOREM J!E = <<c>>
BY DEF J!E, D
====
