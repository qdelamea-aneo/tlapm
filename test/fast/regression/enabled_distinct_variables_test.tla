---- MODULE enabled_distinct_variables_test ----

\* Expansion of ENABLED and \cdot when a variable bound by \EE and a declared
\* variable have the same name.

EXTENDS TLAPS, Integers

F(a) == \EE x : [](x = 1 => ENABLED (x' # a'))
G(a) == \EE x : [](x = 1 => ENABLED (x' # a'))

VARIABLE x

THEOREM F(x) => G(x)
BY ExpandENABLED, PTL DEF F, G

THEOREM ENABLED (x' = 1 /\ x' = 1)
BY ExpandENABLED

THEOREM ASSUME NEW VARIABLE y PROVE ENABLED (x' = 1 /\ y' = 2 /\ x' = 1)
BY ExpandENABLED

\* Nested occurrences
THEOREM ENABLED (x' = 1 /\ (ENABLED (x' = 2))')
BY ExpandENABLED

THEOREM (x = 0) => ((x' = 1) \cdot (x = 1))
BY ExpandCdot

====
