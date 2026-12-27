---- MODULE names_two_declarations_test ----
(* The constants of NamesConstant and NamesConstantToo are two constants.  The
   name stands for the one of the module that is extended first. *)
EXTENDS NamesConstant, TLAPS
---- MODULE U ----
EXTENDS NamesConstant, NamesConstantToo
CONSTANT c
THEOREM P = <<c>>
  BY DEF P
====
---- MODULE V ----
EXTENDS NamesConstantToo, NamesConstant
CONSTANT c
THEOREM PToo = <<c, 1>>
  BY DEF PToo
====
====
nostderr: status:failed
