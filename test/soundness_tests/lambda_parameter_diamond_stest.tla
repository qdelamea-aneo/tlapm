---- MODULE lambda_parameter_diamond_stest ----
(* As lambda_parameter_box_stest, for <>.  Bad is false when x is 0 and
   then 1. *)
EXTENDS TLAPS
VARIABLE x
Op(F(_)) == F(x)
THEOREM T == Op(LAMBDA a : <>(a = 1)) <=> Op(LAMBDA a : a = 1) OBVIOUS
THEOREM Bad == <>(x = 1) => x = 1 BY T DEF Op
====
