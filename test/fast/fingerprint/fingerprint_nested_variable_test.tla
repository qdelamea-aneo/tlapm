---- MODULE fingerprint_nested_variable_test ----
(* The assumption of the first theorem is false.  The one of the second
theorem is w = 0, about the variable declared outside of it, so this
theorem is false.
*)

EXTENDS TLAPS

VARIABLE w

THEOREM ASSUME ASSUME NEW VARIABLE v PROVE v = 0
        PROVE  FALSE
BY SMT

THEOREM ASSUME ASSUME NEW VARIABLE v PROVE w = 0
        PROVE  FALSE
BY SMT

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/4 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/4 obligations failed
