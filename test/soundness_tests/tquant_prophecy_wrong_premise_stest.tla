---- MODULE tquant_prophecy_wrong_premise_stest ----
(* The action of the consequent constrains p more than the predicted
   action of the antecedent does (p' = p is added).
   The theorem is false for y = 0, 1, 0, 1, ...: the antecedent holds;
   the consequent requires p = y' and p' = p at each step. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ({0, 1} # {}) /\ [][\E i \in {0, 1} : i = y']_y
        => \EE p : /\ p \in {0, 1}
                   /\ [][y' # y /\ p = y' /\ p' = p /\ p' \in {0, 1}]_<<p, y>>
BY EEProphecy
====
