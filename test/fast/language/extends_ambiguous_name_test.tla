---- MODULE extends_ambiguous_name_test ----
(* Two extended modules define Different, with different values.  SANY takes
   the first definition, with a warning. *)
EXTENDS ExtendsScopeA, ExtendsScopeB
THEOREM Different = 2
BY DEF Different
====
result: 3
stderr: The name Different is ambiguous
nostderr: status:proved
