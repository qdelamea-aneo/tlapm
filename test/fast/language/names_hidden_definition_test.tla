---- MODULE names_hidden_definition_test ----
(* In V the name P stands for the one of NamesConstant.  No proof can name the
   P of this module there, so it is always expanded. *)
EXTENDS TLAPS
P == 2
---- MODULE U ----
Q == P
====
---- MODULE V ----
EXTENDS NamesConstant, U
THEOREM Q = 2
  BY DEF Q
THEOREM P = <<c>>
  BY DEF P
====
====
nostderr: status:failed
