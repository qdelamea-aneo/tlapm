---- MODULE Main ----
EXTENDS A, Integers, TLAPS
I == INSTANCE A WITH c <- c + 1
THEOREM I!G!1 = c   BY DEF P
====
