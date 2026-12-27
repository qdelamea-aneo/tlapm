---- MODULE NamesConstantInner ----
(* For names_instance_shared_submodule_stest. *)
CONSTANT c
ASSUME A == c = 1
---- MODULE K ----
THEOREM T == c = 1
  BY A
====
====
