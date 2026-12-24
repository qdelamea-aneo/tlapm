---- MODULE label_temporal_missing_parameter_test ----

\* A label in the scope of \EE must list every identifier bound around it,
\* also the c bound by \A: otherwise y would replace c instead of x.

EXTENDS TLAPS

VARIABLE y

P(a) == \A c : \EE x : lab(x) :: [](x = x)

THEOREM P(y)!lab(y)
BY PTL

====
result: 3
stderr: Label lab must contain the identifier .c' as parameter
nostderr: Assertion failed
sany-rejects: Label lab must contain formal parameter `c'
