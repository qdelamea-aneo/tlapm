---- MODULE names_instance_other_assumption_test ----
(* No proof in W can use the assumption of NamesConstantAssume, which
   NamesConstantSubmodule does not extend.  So J!T does not assume it. *)
EXTENDS NamesConstantAssume, NamesConstantSubmodule
J == INSTANCE W WITH c <- 3
THEOREM J!T
  BY J!T
====
nostderr: status:failed
