---- MODULE instance_enabled_lambda_parameter_stest ----
(* An instantiated operator with a parameter inside ENABLED, as the argument
   of a second-order operator that is not expanded.  I!D(u) is u = 1 for a
   constant u, but Op(I!D) is I!D(y'), that is
   ENABLED (x' = 0 /\ y' = 1) with x renamed: TRUE.  Replacing the
   instantiated ENABLED by a quantifier inside LAMBDA u : ... is correct for
   constant values of u only, and Op gives it another one.
   Wrong is false for a step with y' # 1; with Op(I!D), which holds, it
   gave y' = 1. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLE x
D(u) == ENABLED (x' = 0 /\ u = 1)
====

VARIABLE y
I == INSTANCE M WITH x <- y
Op(F(_)) == F(y')

THEOREM Holds == Op(I!D)
BY ExpandENABLED DEF Op, I!D

THEOREM Wrong == Op(I!D) = Op(LAMBDA u : u = 1)
BY ExpandENABLED DEF I!D
====
