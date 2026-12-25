---- MODULE instance_enabled_lambda_parameter_visible_stest ----
(* As lambda_parameter_enabled_stest, for a definition of an instantiated
   module: the parameter of the LAMBDA is in the special form of ENABLED. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLE x
D(p) == ENABLED (x' = 0 /\ p = 1)
====

VARIABLES y, z
I == INSTANCE M WITH x <- y
Op(F(_)) == F(z')
THEOREM L == \A c : I!D(c) = (c = 1) BY ExpandENABLED DEF I!D
THEOREM T == Op(I!D) = Op(LAMBDA a : a = 1) BY L DEF I!D
THEOREM E == Op(I!D) BY ExpandENABLED DEF Op, I!D
THEOREM Bad == z' = 1 BY T, E DEF Op
====
