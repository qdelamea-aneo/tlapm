---- MODULE TupleTest ----
EXTENDS Integers, TLAPS
VARIABLES x, m
F(u) == u[1]
G(u, w, h) == h + w[2]
H == INSTANCE AuxHistory WITH F <- F, G <- G
THEOREM \EE h : H!Hist(<<x, m>>, h)
BY H!History, AAElim
THEOREM \A c : \EE h : H!Hist(<<x, c>>, h)
<1>1. TAKE c
<1>2. QED BY H!History, AAElim
====
