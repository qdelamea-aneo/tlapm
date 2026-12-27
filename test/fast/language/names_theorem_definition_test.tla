---- MODULE names_theorem_definition_test ----
(* A theorem cannot have the name of a definition. *)
EXTENDS TLAPS
D == 1 = 2
THEOREM 1 = 1
  OBVIOUS
THEOREM D == 2 = 2
  OBVIOUS
THEOREM FALSE
  BY D DEF D
====
result: 3
stderr: (Multiply-defined|already defined or declared)
nostderr: status:proved
