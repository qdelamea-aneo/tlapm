---- MODULE case_temporal_equality_test ----

\* A cited fact is trivial when a visible fact is equal to it up to the names
\* of the bound variables.

EXTENDS TLAPS, Integers

VARIABLE y

THEOREM ASSUME (CASE y = 1 -> 1 [] y = 2 -> 5 [] OTHER -> 7) = 7
        PROVE  y # 1
BY (CASE y = 1 -> 1 [] y = 2 -> 5 [] OTHER -> 7) = 7, SMT

THEOREM ASSUME \EE x : [](x = y)
        PROVE  \EE z : [](z = y)
BY \EE z : [](z = y), PTL

====
