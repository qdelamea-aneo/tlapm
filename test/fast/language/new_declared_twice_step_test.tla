---- MODULE new_declared_twice_step_test ----
(* The same in a step.  The same name in two steps, or in a theorem and in a
   later definition, is legal: see new_same_name_test. *)
EXTENDS TLAPS
THEOREM ASSUME NEW VARIABLE x PROVE x' = x
<1>1. ASSUME NEW VARIABLE x PROVE x = x
  OBVIOUS
<1> QED
  BY <1>1
====
result: 3
stderr: `x' is declared by NEW in the scope of another NEW
nostderr: status:proved
