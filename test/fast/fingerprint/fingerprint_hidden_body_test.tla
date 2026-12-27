---- MODULE fingerprint_hidden_body_test ----
(* The body of a definition is a part of the fingerprint, also if a step does
not name the definition: the result for the theorem of M1 is not used for
that of M2, although D has the same level in both.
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
nostderr: already:true
stderr: All 2 obligations proved
