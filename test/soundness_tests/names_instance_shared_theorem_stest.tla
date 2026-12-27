---- MODULE names_instance_shared_theorem_stest ----
(* T has been proved from the assumption H, which is not one of U and does not
   hold for the constant of the instance. *)
EXTENDS NamesConstant0, TLAPS
ASSUME H == c = 1
---- MODULE U ----
EXTENDS NamesConstant0
THEOREM T == c = 1
BY H
====
J == INSTANCE U WITH c <- 2
THEOREM 2 = 1
BY J!T
====
