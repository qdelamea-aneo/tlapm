---- MODULE fingerprint_hidden_operator_parameter_test ----
(* The conditions under which a hidden definition is Leibniz are those of its
body after the expansion of the LETs.  The second theorem is false, for
x = y = 0.
*)

EXTENDS TLAPS

VARIABLES x, y

Ap(op(_), a) == op(a)
Ig(op(_), a) == LET L(h(_), w) == h(a) = x IN L(op, ENABLED (x' = a))
G(a) == Ig(LAMBDA u : u, a)
B(a) == Ap(LAMBDA u : u = u /\ ENABLED (x' = 0 /\ u' = 1), a)

THEOREM ASSUME x = y PROVE G(x) = G(y)
OBVIOUS

THEOREM ASSUME x = y PROVE B(x) = B(y)
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
