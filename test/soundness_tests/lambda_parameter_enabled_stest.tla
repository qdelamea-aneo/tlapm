---- MODULE lambda_parameter_enabled_stest ----
(* As lambda_parameter_prime_stest, with ENABLED: Op(LAMBDA a : D(a)) is
   ENABLED (y' = 0 /\ z' = 1), that is TRUE, and Op(LAMBDA a : a = 1) is z' = 1. *)
EXTENDS TLAPS
VARIABLES y, z
D(p) == ENABLED (y' = 0 /\ p = 1)
Op(F(_)) == F(z')
THEOREM L == \A c : D(c) = (c = 1) BY ExpandENABLED DEF D
THEOREM T == Op(LAMBDA a : D(a)) = Op(LAMBDA a : a = 1) BY L
THEOREM E == D(z') BY ExpandENABLED DEF D
THEOREM Bad == z' = 1 BY T, E DEF Op
====
