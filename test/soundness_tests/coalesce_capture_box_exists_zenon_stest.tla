---- MODULE coalesce_capture_box_exists_zenon_stest ----

\* The theorem is false for c = 2 in a behavior where y = 0 forever.
\* P1(2) holds with witness 1, while P2(2) requires 2 = 1.
\*
\* The two []-formulas were named by the same printed text: the constant
\* c of the context and the bound variable c are both printed "c".

EXTENDS TLAPS

VARIABLE y

P1(z) == [](\E c : c # z /\ c = 1 /\ y = 0)
P2(z) == [](\E c : c # z /\ z = 1 /\ y = 0)

THEOREM ASSUME NEW c PROVE P1(c) => P2(c)
BY Zenon DEF P1, P2

====
