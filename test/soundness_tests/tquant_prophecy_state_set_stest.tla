---- MODULE tquant_prophecy_state_set_stest ----
(* The set of predictions {y} is not a constant.
   The theorem is false for a behavior in which y changes twice: the
   antecedent is valid; in the consequent, p = y is required at each step
   that changes y, and p' \in {y} sets p to the OLD value of y, which is
   wrong at the next change of y. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ({y} # {}) /\ [][\E i \in {y} : i = y]_y
        => \EE p : /\ p \in {y}
                   /\ [][y' # y /\ p = y /\ p' \in {y}]_<<p, y>>
BY EEProphecy
====
