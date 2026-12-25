---- MODULE lambda_parameter_box_stest ----
(* The parameter of a LAMBDA is not a constant: Op(LAMBDA a : [](a = 1)) is
   [](x = 1).  Bad is false when x is 1 and then 0. *)
EXTENDS TLAPS
VARIABLE x
Op(F(_)) == F(x)
THEOREM T == Op(LAMBDA a : [](a = 1)) <=> Op(LAMBDA a : a = 1) OBVIOUS
THEOREM Bad == x = 1 => [](x = 1) BY T DEF Op
====
