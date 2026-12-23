---- MODULE fingerprint_bounded_kind_test ----
(* The second theorem is false: a state function in {0, 1} may change.  The
first one is about a constant.
*)

EXTENDS TLAPS

THEOREM ASSUME NEW CONSTANT s \in {0, 1} PROVE s' = s
OBVIOUS

THEOREM ASSUME NEW STATE s \in {0, 1} PROVE s' = s
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
sany-rejects: ***Parse Error***
