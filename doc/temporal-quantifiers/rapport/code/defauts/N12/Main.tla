---- MODULE Main ----
EXTENDS NamesConstant0
D == <<c>>
---- MODULE U ----
EXTENDS NamesConstant0
E == D
====
I == INSTANCE U WITH c <- 5
====
