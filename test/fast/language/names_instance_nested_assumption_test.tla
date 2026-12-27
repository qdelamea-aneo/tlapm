---- MODULE names_instance_nested_assumption_test ----
(* The assumption of NamesConstantAssume holds in this module.  So the theorems
   of I need not assume it, in U and in all modules that get a copy of I. *)
EXTENDS NamesConstantAssume, TLAPS
---- MODULE U ----
EXTENDS NamesConstant
I == INSTANCE NamesConstantTheorem
THEOREM I!V
  BY I!V
====
---- MODULE W ----
EXTENDS U
THEOREM I!V
  BY I!V
====
J == INSTANCE U
THEOREM J!I!V
  BY J!I!V
====
nostderr: status:failed
