---- MODULE subexpression_instance_bound_variable_stest ----
(* I(4)!A!(3) is 3 = 4: the parameter a of the instance is not the variable a
   of A. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANTS S, x
A == {a \in S : a = x}
====
CONSTANT S
I(a) == INSTANCE Inner WITH x <- a
THEOREM I(4)!A!(3)
  OBVIOUS
====
