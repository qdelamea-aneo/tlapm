---- MODULE fingerprint_hidden_body_test ----
(* A step does not depend on the body of a definition that it does not name,
if the bodies have the same level: the result for the theorem of M1 is used
for that of M2.
*)

EXTENDS TLAPS

VARIABLE x

---- MODULE M1 ----
D(a) == LET b == x IN a = b /\ b = 1
THEOREM ASSUME NEW c, NEW d, c = d PROVE D(c) = D(d)
OBVIOUS
====

---- MODULE M2 ----
D(a) == IF x = 2 THEN a ELSE {a}
THEOREM ASSUME NEW c, NEW d, c = d PROVE D(c) = D(d)
OBVIOUS
====

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: already:true
stderr: All 2 obligations proved
