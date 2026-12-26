---- MODULE fingerprint_hidden_unchanged_test ----
(* D and E are hidden and of level 2.  A prover receives the same obligation
for both, although UNCHANGED 0 can be written as 0 = 0.  The second and the
last theorem are false.
*)

EXTENDS TLAPS

VARIABLE x

D == UNCHANGED 0
E == x = 0 /\ x' = x'

THEOREM (ENABLED D) => [](ENABLED D)
OBVIOUS

THEOREM (ENABLED E) => [](ENABLED E)
OBVIOUS

THEOREM ASSUME NEW c \in {ENABLED D} PROVE [](c \in {ENABLED D})
OBVIOUS

THEOREM ASSUME NEW c \in {ENABLED E} PROVE [](c \in {ENABLED E})
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 4/4 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 4/4 obligations failed
