------------- MODULE levelcomparison_temporal_capture_stest --------------

\* F is valid, because its x is bound.  G(x) is x = 1 for the declared x,
\* although it has a \EE too.  The theorem is false for a behavior where
\* the declared x is 0.

EXTENDS TLAPS, Integers

F == \EE x : x = 1
G(a) == \EE z : a = 1

THEOREM ASSUME NEW VARIABLE x,
               ASSUME NEW CONSTANT c PROVE F
        PROVE  G(x)
BY LevelComparison DEF F, G

============================================================
