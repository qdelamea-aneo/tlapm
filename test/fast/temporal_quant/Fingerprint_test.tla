---- MODULE Fingerprint_test ----
(* The verdict of a rule is never stored in the fingerprints file: the
   checker is cheap, and its verdict depends on information that is not in
   the fingerprint of an obligation (provenance of the facts).  In the
   second run the obligation is checked again, not found in the file. *)
EXTENDS TLAPS
VARIABLE x

THEOREM ASSUME NEW VARIABLE y, [](y = x) PROVE \EE h : [](h = x)
BY EEIntro
====
command: rm -rf .tlacache/Fingerprint_test.tlaps
command: ${TLAPM} --toolbox 0 0 ${FILE}
command: ${TLAPM} --toolbox 0 0 ${FILE}
stderr: prover:eeintro
stderr: already:false
stderr: All 2 obligations proved
nostderr: already:true
