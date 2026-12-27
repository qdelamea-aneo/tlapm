---- MODULE subexpression_instance_facts_test ----
(* The parts of a definition of an instance mention theorems and assumptions of
   the instantiated module. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
CONSTANT c
ASSUME U == c = 1
THEOREM T == 1 = 1
  OBVIOUS
THEOREM R == U /\ 2 = 2
  BY U
D == <<T, U>>
---- MODULE Nested ----
THEOREM V == c = c
  OBVIOUS
E == <<V, 5>>
====
K == INSTANCE Nested
====
---- MODULE Constants ----
THEOREM W == 3 = 3
  OBVIOUS
F == <<W, 6>>
====
I == INSTANCE Inner WITH c <- 4
J(x) == INSTANCE Inner WITH c <- x
THEOREM I!D!1 = TRUE /\ I!D!2 = (4 = 1)
  BY DEF I!T, I!U
THEOREM J(7)!D!2 = (7 = 1)
  BY DEF J!U
THEOREM I!K!E!1
  BY I!K!V
M(x) == INSTANCE Constants
THEOREM M(8)!F!1 = TRUE
  BY DEF M!W
---- MODULE Other ----
INSTANCE Inner WITH c <- 3
THEOREM D!2 = (3 = 1) /\ R!1 = (3 = 1)
  BY DEF U
====
---- MODULE Another ----
EXTENDS Inner
L == INSTANCE Inner WITH c <- 6
THEOREM L!D!1
  BY T
====
---- MODULE Both ----
EXTENDS Inner, Another
THEOREM D!1
  BY T
====
====
nostderr: status:failed
