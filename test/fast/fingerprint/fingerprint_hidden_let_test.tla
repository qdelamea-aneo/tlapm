---- MODULE fingerprint_hidden_let_test ----
(* The level of a hidden definition is that of its body after the expansion
of the LETs in it: D is constant, B and C are not.  The last two theorems are
false.
*)

EXTENDS TLAPS

VARIABLE x

D == LET S(op(_), b) == op(b) IN S(LAMBDA u : 0, x)
B == LET S(op(_), b) == op(b) IN S(LAMBDA u : u, x)
C == x

THEOREM D' = D
OBVIOUS

THEOREM B' = B
OBVIOUS

THEOREM C' = C
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 2/3 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 2/3 obligations failed
