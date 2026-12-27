---- MODULE NamesConstantInner ----
(* For names_instance_shared_submodule_test. *)
CONSTANT c
ASSUME A == c = 1
---- MODULE K ----
H == <<c>>
THEOREM T == c = 1
  BY A
====
====
