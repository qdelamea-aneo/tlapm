---- MODULE instance_let_facts_module ----
CONSTANT c
D == <<c, 1>>
F(x) == x = D
ASSUME H == c = 1
THEOREM T == \A x : F(x) => x = <<c, 2>>
  OMITTED
THEOREM U == H /\ T
  OMITTED
====
