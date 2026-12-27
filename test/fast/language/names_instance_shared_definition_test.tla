---- MODULE names_instance_shared_definition_test ----
(* J!A is the c of NamesConstantToo for SANY, and Q is the c of
   NamesConstant.  Q depends on the constant that the instance replaces,
   which is not supported. *)
EXTENDS NamesConstant, TLAPS
Q == c
---- MODULE T ----
EXTENDS NamesConstant
A == c
====
---- MODULE U ----
EXTENDS NamesConstantToo
J == INSTANCE T
THEOREM J!A = Q
  BY DEF J!A, Q
====
====
result: 3
stderr: in common with the module that contains it
nostderr: status:proved
