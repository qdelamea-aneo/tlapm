---- MODULE instance_assumption_hide_test ----
(* The assumption of an instantiated module is not a fact, so HIDE has nothing
   to hide: tlapm stopped. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANT c
ASSUME Ax == c = 1
THEOREM T == c = 1
  BY Ax
====
I == INSTANCE Inner WITH c <- 1
J(a) == INSTANCE Inner WITH c <- a
HIDE I!Ax, J(2)!Ax
THEOREM 1 = 1
<1> HIDE I!Ax
<1> QED
  OBVIOUS
====
stderr: HIDE does nothing here
stderr: obligation[s]* proved
