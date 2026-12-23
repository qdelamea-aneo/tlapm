---- MODULE fingerprint_nested_context_test ----
(* The assumptions of the first theorem contradict each other.  The second
theorem is false for a = 1 and b = 0.
*)

EXTENDS TLAPS

THEOREM ASSUME NEW a, NEW b, b # 0,
               ASSUME NEW x PROVE b = 0
        PROVE  a = 0
OBVIOUS

THEOREM ASSUME NEW a, NEW b, a # 0,
               ASSUME NEW x PROVE b = 0
        PROVE  a = 0
OBVIOUS

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/2 obligations failed
