---- MODULE TrouHypothese ----
EXTENDS Reglage, TLAPS
---- MODULE Detail ----
EXTENDS Loi
====
J == INSTANCE Detail WITH c <- 2
THEOREM 2 = 1
BY J!T
====
