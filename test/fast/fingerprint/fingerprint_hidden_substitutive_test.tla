---- MODULE fingerprint_hidden_substitutive_test ----
(* G and F are hidden and both of state level, but only the parameter of G
can be substituted.  The second theorem is false: when x is 0, F(x) holds
by taking 1 as the next value of x, but F(0) is ENABLED (0 = 1).
*)

EXTENDS TLAPS

VARIABLES x, y

G(a) == a = y
F(a) == ENABLED (a' = 1)

THEOREM ASSUME x = 0, G(x) PROVE G(0)
OBVIOUS

THEOREM ASSUME x = 0, F(x) PROVE F(0)
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
