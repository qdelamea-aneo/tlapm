---- MODULE names_extends_same_instance_test ----
(* The two extended modules contain the same instance of NamesHidden: D and T
   have one meaning. *)
EXTENDS NamesInstanceA, NamesInstanceB, TLAPS
THEOREM D[2] = 1
  BY T
====
nostderr: status:failed
