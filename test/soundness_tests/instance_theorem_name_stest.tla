---- MODULE instance_theorem_name_stest ----
(* J!U is -4 > -1.  That U is proved in Inner says only that J!U follows from
   the assumption -4 = 0.  J!U meant the implication here, and -4 > -1 in the
   definitions of the modules that instantiate this one. *)
EXTENDS Integers, TLAPS
---- MODULE Inner ----
EXTENDS Integers, TLAPS
CONSTANT c
ASSUME Ax == c = 0
THEOREM T == ASSUME c > -5 PROVE c > -3
  BY Ax
THEOREM U == c > -1
  BY Ax
====
J == INSTANCE Inner WITH c <- -4
THEOREM J!U
  BY J!U
====
