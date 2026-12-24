---- MODULE fingerprint_pragma_argument_test ----
(* A pragma may have a definition, so its arguments matter.  The second
theorem is false.
*)

EXTENDS TLAPS

F(a) == a = 0 (*{ by (prover:"smt3"; timeout:"5"; tactic:"1") }*)

THEOREM F(0)
BY DEF F

THEOREM F(1)
BY DEF F

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
