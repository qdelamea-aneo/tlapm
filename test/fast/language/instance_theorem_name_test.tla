---- MODULE instance_theorem_name_test ----
(* The name of a theorem of an instance is its statement.  In BY it is what is
   known: the statement under the assumptions of the instantiated module. *)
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
K == INSTANCE Inner WITH c <- 0
I(a) == INSTANCE Inner WITH c <- a
THEOREM K!U
  BY K!U
THEOREM K!T
  BY K!T, K!Ax DEF K!Ax
THEOREM ~ J!U /\ ~ J!T
  OBVIOUS
THEOREM -4 = 0 => J!U
  BY J!U
THEOREM J!T!1 /\ ~ J!T!2
  OBVIOUS
THEOREM I(-4)!T!1 /\ ~ I(-4)!T!2 /\ ~ I(-4)!U
  OBVIOUS
THEOREM [](K!U)
<1> USE K!U
<1>1. K!U
  OBVIOUS
<1> HIDE K!U
<1> QED
  BY <1>1, PTL
====
nostderr: status:failed
