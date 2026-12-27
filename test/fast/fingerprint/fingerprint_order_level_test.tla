---- MODULE fingerprint_order_level_test ----
(* L is about an expression that cannot mention w.  LevelComparison applies it
to D, which is defined before w is declared, but not to E.  The theorem F1 is
false.
*)

EXTENDS TLAPS

THEOREM L == ASSUME NEW STATE P, NEW VARIABLE w PROVE ENABLED (w' # P')
OMITTED

VARIABLE z
D == z

THEOREM ASSUME NEW VARIABLE w PROVE ENABLED (w' # D')
BY L, LevelComparison

VARIABLE w
E == w

THEOREM F1 == ENABLED (w' # E')
BY L, LevelComparison

THEOREM F2 == ~ ENABLED (w' # w')
BY ExpandENABLED

THEOREM FALSE
BY F1, F2 DEF E

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/11 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/11 obligations failed
