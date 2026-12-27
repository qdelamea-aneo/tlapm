---- MODULE NamesText ----
(* For names_same_definition_test. *)
CONSTANT e
LOCAL D == 1
F == \A y \in {5} : D = y /\ e = e
THEOREM T == ~F
  BY DEF D, F
====
