---- MODULE enabledrewrites_lambda_parameter_stest ----
(* The parameter a of the LAMBDA stands for the action x' = 1, so ENABLED a is
   not a.  T is false for a step to a state with x = 0. *)
EXTENDS TLAPS
VARIABLE x
Op(F(_)) == F(x' = 1)
THEOREM T == Op(LAMBDA a : ENABLED a) = Op(LAMBDA a : a) BY ENABLEDrewrites
THEOREM E == ENABLED (x' = 1) BY ExpandENABLED
THEOREM Bad == x' = 1 BY T, E DEF Op
====
