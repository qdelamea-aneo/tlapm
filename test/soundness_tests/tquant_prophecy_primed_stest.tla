---- MODULE tquant_prophecy_primed_stest ----
(* The predicted value i occurs primed in the action.  For the constant i
   of the antecedent, i' = i is true; for the variable p, p' = p is a
   constraint.
   The theorem is false for y = 0, 1, 0, 1, ...: the antecedent holds
   (the new value of y is in {0, 1}); the consequent requires p = y' and
   p' = p at each step, so p cannot follow y. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ({0, 1} # {}) /\ [][\E i \in {0, 1} : i = y' /\ i' = i]_y
        => \EE p : /\ p \in {0, 1}
                   /\ [][y' # y /\ p = y' /\ p' = p /\ p' \in {0, 1}]_<<p, y>>
BY EEProphecy
====
