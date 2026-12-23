---- MODULE coalesce_rigid_equality_test ----

\* A constant is a parameter of the symbol that replaces a temporal
\* formula, so that equal constants can be exchanged in the formula.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW c, NEW d, c = d PROVE [](x = c) <=> [](x = d)
BY SMT

THEOREM ASSUME NEW c, NEW d, c = d PROVE [](x = c) <=> [](x = d)
BY Zenon

THEOREM ASSUME NEW c, NEW d, c = d PROVE [](x = c) <=> [](x = d)
BY Isa

\* The same constant can occur several times.
THEOREM ASSUME NEW c, NEW d, c = d PROVE <>(x = <<c, c>>) => <>(x = <<c, d>>)
BY SMT

\* A constant is a witness for a quantifier over a temporal formula.
THEOREM ASSUME NEW d, [](x = d) PROVE \E c : [](x = c)
OBVIOUS

THEOREM ASSUME NEW d, [](x = d) PROVE \E c : [](x = c)
<1> WITNESS d
<1> QED BY PTL

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
