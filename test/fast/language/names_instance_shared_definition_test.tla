---- MODULE names_instance_shared_definition_test ----
(* J!A is the c of NamesConstantToo, and Q is the c of NamesConstant. *)
EXTENDS NamesConstant, TLAPS
Q == c
---- MODULE T ----
EXTENDS NamesConstant
A == c
THEOREM A = Q
  BY DEF A, Q
====
---- MODULE U ----
EXTENDS NamesConstantToo
J == INSTANCE T
THEOREM J!A = c
  BY DEF J!A
====
====
nostderr: status:failed
