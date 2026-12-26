---- MODULE fingerprint_hidden_leibniz_test ----
(* Whether a hidden definition is Leibniz depends on its body after the
expansion of the LETs and of the definitions that the step names: G(a) is
a = x, whereas B and C are not Leibniz.  The second and the last theorem are
false, for x = y = 0.
*)

EXTENDS TLAPS

VARIABLES x, y

K(w) == x
G(a) == a = K(ENABLED (x' = a))
B(a) == a = a /\ ENABLED (x' = 0 /\ a' = 1)
H(a) == LET L(w) == a = x IN L(ENABLED (x' = a))
C(a) == LET L(w) == w IN L(a = a /\ ENABLED (x' = 0 /\ a' = 1))

THEOREM ASSUME x = y PROVE G(x) = G(y)
BY DEF K

THEOREM ASSUME x = y PROVE B(x) = B(y)
BY DEF K

THEOREM ASSUME x = y PROVE H(x) = H(y)
OBVIOUS

THEOREM ASSUME x = y PROVE C(x) = C(y)
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 2/4 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 2/4 obligations failed
