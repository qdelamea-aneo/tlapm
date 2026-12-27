---- MODULE new_declared_twice_test ----
(* For SANY, which prints a warning, the last c is the first one.  Then the
   assumption says that this c is 0, and FALSE does not follow.  If it were the
   second one, the assumption would say that everything is 0. *)
EXTENDS TLAPS
THEOREM ASSUME NEW c, ASSUME NEW c PROVE c = 0 PROVE FALSE
  OBVIOUS
====
result: 3
stderr: `c' is declared by NEW in the scope of another NEW
nostderr: status:proved
