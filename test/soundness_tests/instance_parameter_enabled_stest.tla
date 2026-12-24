---- MODULE instance_parameter_enabled_stest ----

\* M!D equals FALSE for a constant c.  I(x)!D reads ENABLED (x' # x), that is
\* TRUE: the parameter a stands for a variable here.  SANY rejects I(x)!D.
\* The theorem is false: a step can change x.
EXTENDS TLAPS

---- MODULE M ----
CONSTANT c
D == ENABLED (c' # c)
====

VARIABLE x

I(a) == INSTANCE M WITH c <- a

THEOREM ~I(x)!D
BY ExpandENABLED DEF I!D

====
sany-rejects: Level error in applying operator I!D:
