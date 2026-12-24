---- MODULE enabled_nested_binder_stest ----
(* A quantifier between two nested ENABLED.  The inner ENABLED is
   ENABLED (y' = 1 /\ 1 # 5), that is TRUE, so the left-hand side is TRUE.
   With ExpandENABLED the bound variable i was replaced, inside the inner
   ENABLED, by the constant that stands for the y' of the outer one:
       \E y_1, z_1 : y_1 = 5 /\ z_1 = 5
                     /\ \E i \in {1} : \E y_2 : y_2 = y_1 /\ y_1 # 5
   which is FALSE. *)
EXTENDS TLAPS
VARIABLES y, z
THEOREM Wrong ==
    ENABLED (y' = 5 /\ z' = 5 /\ \E i \in {1} : ENABLED (y' = i /\ i # 5))
    <=> FALSE
BY ExpandENABLED
====
