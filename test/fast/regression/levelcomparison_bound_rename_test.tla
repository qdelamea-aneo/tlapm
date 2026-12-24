---- MODULE levelcomparison_bound_rename_test ----

\* LevelComparison identifies formulas that differ in the names of bound
\* identifiers, and compares all the arms of CASE.

EXTENDS TLAPS

CONSTANT P(_, _)

THEOREM ASSUME ASSUME NEW CONSTANT c PROVE \E x : P(x, c),
               NEW CONSTANT d
        PROVE  \E z : P(z, d)
BY LevelComparison

THEOREM ASSUME ASSUME NEW STATE p PROVE \EE h, k : [](h = p /\ k = h),
               NEW STATE q
        PROVE  \EE i, j : [](i = q /\ j = i)
BY LevelComparison

THEOREM ASSUME ASSUME NEW CONSTANT c
               PROVE  (CASE c = 1 -> 1 [] c = 2 -> c [] OTHER -> 3) = 2,
               NEW CONSTANT d
        PROVE  (CASE d = 1 -> 1 [] d = 2 -> d [] OTHER -> 3) = 2
BY LevelComparison

====
