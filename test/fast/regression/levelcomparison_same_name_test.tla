---- MODULE levelcomparison_same_name_test ----

\* LevelComparison distinguishes declarations that have the same name, so it
\* does not reject these uses.

EXTENDS TLAPS

---- MODULE M ----
CONSTANT k
D == k
LEMMA T == ASSUME NEW CONSTANT c PROVE k = D /\ c = c
BY DEF D
==================

CONSTANT c
I == INSTANCE M WITH k <- c

THEOREM ASSUME NEW CONSTANT d PROVE c = I!D /\ d = d
BY I!T, LevelComparison

\* The variables of a lemma can become the variables of the module.
LEMMA L == ASSUME NEW VARIABLE x, NEW VARIABLE y, NEW ACTION A
           PROVE  A => (ENABLED (x' = 1 /\ y' = 2) => A)
OBVIOUS

VARIABLES x, y

THEOREM ASSUME NEW STATE P
        PROVE  P => (ENABLED (x' = 1 /\ y' = 2) => P)
BY L, LevelComparison

====
