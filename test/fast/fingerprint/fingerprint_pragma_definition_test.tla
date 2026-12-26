---- MODULE fingerprint_pragma_definition_test ----
(* A definition with a pragma is expanded although no step names it, so its
body matters.  The theorem of M2 is false.
*)

EXTENDS TLAPS

---- MODULE M1 ----
EXTENDS TLAPS
P == 1 = 1 (*{ by (prover:"smt3"; timeout:"5"; tactic:"1") }*)
THEOREM T == P
OBVIOUS
====

---- MODULE M2 ----
EXTENDS TLAPS
P == 1 = 2 (*{ by (prover:"smt3"; timeout:"5"; tactic:"1") }*)
THEOREM T == P
OBVIOUS
====

I == INSTANCE M2

THEOREM FALSE
BY I!T, SMT DEF I!P

====================================
parser: tlapm
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/5 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/5 obligations failed
