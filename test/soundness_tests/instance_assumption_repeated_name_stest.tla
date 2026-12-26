---- MODULE instance_assumption_repeated_name_stest ----
(* Two assumptions of the extended modules have the name A. *)
EXTENDS Integers, ScopeAssumeTwice
CONSTANT e
ASSUME A == e = 1
I == INSTANCE ScopeAssumeInner WITH d <- e
THEOREM FALSE
BY A, I!InnerNegative
====
