---- MODULE instance_parameter_enabled_test ----

\* M!D equals FALSE for a constant c.  TLAPM uses this when it instantiates the
\* module, so the parameter a must stand for constants only.  SANY rejects I(x)!D.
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
result: 3
stderr: Cannot instantiate module 'M': a parameter is substituted for the constant 'c'
sany-rejects: Level error in applying operator I!D:
