---- MODULE extends_ambiguous_name_test ----
(* Two extended modules define Different, with different values.  As for SANY,
   the name stands for the first definition. *)
EXTENDS ExtendsScopeA, ExtendsScopeB
THEOREM Different = 1
BY DEF Different
====
stderr: the name stands for the first one
nostderr: status:failed
