---- MODULE prime_enabled_instance_operator_test ----
(* The prime of an ENABLED of a parametrized instance: the levels were computed
   for an operator without arguments, and tlapm stopped. *)
EXTENDS TLAPS
VARIABLE x
---- MODULE M ----
VARIABLE b
B == (ENABLED (b' = b))'
====
I(q) == INSTANCE M WITH b <- q
THEOREM T0 == [][I(x)!B]_x
  OMITTED
THEOREM T1 == x = x
  OBVIOUS
THEOREM [][I(x)!B]_x
  BY T0, T1, PTL
====
