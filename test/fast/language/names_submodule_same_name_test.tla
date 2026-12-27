---- MODULE names_submodule_same_name_test ----
(* The definition P is one of the S in NamesSameSubmodule, and not of this S. *)
EXTENDS TLAPS
---- MODULE S ----
EXTENDS NamesSameSubmodule
R == P
====
K == INSTANCE S
THEOREM K!R = 12
  BY DEF K!R, K!P
====
nostderr: status:failed
