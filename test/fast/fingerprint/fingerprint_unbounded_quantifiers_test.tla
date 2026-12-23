---- MODULE fingerprint_unbounded_quantifiers_test ----
(* The second theorem is false.  It differs from the first one only in which
of the two bound identifiers it refers to, so their fingerprints must
differ.
*)

EXTENDS TLAPS

THEOREM \A u : \E v : v = 0
OBVIOUS

THEOREM \A u : \E v : u = 0
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
