---- MODULE instance_let_assumption_name_stest ----
(* The Q in J!G is the assumption of the instantiated module, that is TRUE. *)
EXTENDS TLAPS
Q == FALSE
THEOREM ~ (LET J == INSTANCE instance_let_assumption_name_module IN J!G)
  BY DEF Q
====
