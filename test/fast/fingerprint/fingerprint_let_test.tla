---- MODULE fingerprint_let_test ----
(* The second theorem is false.  It differs from the first one only in which
of the two LET definitions it refers to.
*)

EXTENDS TLAPS

THEOREM (LET a == 1 b == 2 IN a) = 1
OBVIOUS

THEOREM (LET a == 1 b == 2 IN b) = 1
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
