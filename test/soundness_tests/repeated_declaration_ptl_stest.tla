---- MODULE repeated_declaration_ptl_stest ----

\* The theorem is false when the first x is always 1 and the second x
\* is 0: the goal is about the second x.
\*
\* PTL named the propositional variable for [](x = 1) after the name of
\* the variable x, which does not tell the two declarations apart.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME [](x = 1), NEW VARIABLE x PROVE [](x = 1)
BY PTL

====
sany-rejects: Multiply-defined symbol
