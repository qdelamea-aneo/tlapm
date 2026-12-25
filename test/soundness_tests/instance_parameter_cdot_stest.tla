---- MODULE instance_parameter_cdot_stest ----
(* A parameter is substituted for the CONSTANT c, which occurs unprimed in the
   second argument of \cdot, where it is evaluated in the intermediate state.
   J(y)!D reads (y' # y) \cdot (y = y /\ y' = y), that is y' # y.  Wrong is
   false for a step that changes y.  SANY rejects J(y)!D. *)
EXTENDS TLAPS

---- MODULE M ----
CONSTANT c
VARIABLE x
D == (x' # x) \cdot (x = c /\ x' = x)
====

VARIABLE y
J(a) == INSTANCE M WITH c <- a, x <- y

THEOREM Wrong == ~ J(y)!D
BY ExpandCdot DEF J!D
====
sany-rejects: Level error in applying operator J!D:
