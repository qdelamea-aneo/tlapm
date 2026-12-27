---- MODULE NamesAssumeOne ----
(* For names_instance_assumption_stest: the assumption is not one of K. *)
EXTENDS NamesConstant0
ASSUME H == c = 1
---- MODULE K ----
EXTENDS NamesConstant0
THEOREM T == c = 1
  BY H
====
====
