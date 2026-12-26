---- MODULE ScopeAssumeTwice ----
EXTENDS ScopeAssume
---- MODULE ScopeAssumeInner ----
CONSTANT d
ASSUME A == d < 0
THEOREM InnerNegative == d < 0
BY A
====
====
