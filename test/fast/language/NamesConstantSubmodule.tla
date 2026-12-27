---- MODULE NamesConstantSubmodule ----
(* For names_instance_other_assumption_test. *)
EXTENDS NamesConstant, TLAPS
---- MODULE W ----
EXTENDS NamesConstant
THEOREM T == P = <<c>>
  BY DEF P
====
====
