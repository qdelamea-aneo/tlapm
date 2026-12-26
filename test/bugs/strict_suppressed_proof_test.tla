---- MODULE strict_suppressed_proof_test ----
(* The comment switches the proof off.  It was then not mentioned at all, and
   tlapm printed "All 0 obligation proved". *)
THEOREM FALSE
(*{_}*) OBVIOUS

THEOREM FALSE
<1>1. FALSE
  (*{suppress}*) OBVIOUS
<1> QED
  BY <1>1
====
parser: tlapm
command: ${TLAPM} --strict --nofp ${FILE}
result: 11
stderr: it counts as OMITTED
stderr: 0 missing, 2 omitted
