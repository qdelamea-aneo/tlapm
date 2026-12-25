---- MODULE instance_fairness_hidden_parameter_stest ----
(* An operator parameter under a prime in the action of WF, hidden in the
   argument of S.  I!Fair(z) is WF_y(y' = z'), and its ENABLED formula
   I!En(z), that is ENABLED <<y' = z'>>_y, is TRUE: a step can change y, with
   z' equal to the new y.  It was read as z # y, with the prime of the
   parameter dropped, which made I!Fair(z) hold when y = z forever.
   Wrong is false in a state with z = y. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLE x
S(u) == u
A(p) == x' = S(p)'
En(p) == ENABLED <<A(p)>>_x
Fair(p) == WF_x(A(p))
====

VARIABLES y, z
I == INSTANCE M WITH x <- y

THEOREM I!Fair(z) <=> (<>[]I!En(z) => []<><<I!A(z)>>_y)
BY DEF I!Fair, I!En, I!A, I!S

THEOREM Wrong == I!En(z) <=> (z # y)
BY ExpandENABLED DEF I!En, I!A, I!S
====
