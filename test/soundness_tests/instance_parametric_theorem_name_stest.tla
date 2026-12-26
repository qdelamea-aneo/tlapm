---- MODULE instance_parametric_theorem_name_stest ----
(* As instance_theorem_name_stest, for an instance with a parameter. *)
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
I(a) == INSTANCE Inner WITH c <- a
THEOREM I(-4)!U
  OBVIOUS
====
