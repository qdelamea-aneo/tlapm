---- MODULE instance_unnamed_dependent_definitions_test ----
(* The definitions of the instantiated module refer to each other, one of them
   is LOCAL. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANT d
LOCAL Q == d
R == <<Q, d>>
T == R
====
INSTANCE Inner WITH d <- 1
THEOREM T = R
  BY DEF T
====
nostderr: status:failed
