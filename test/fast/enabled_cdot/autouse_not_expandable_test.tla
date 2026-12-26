---- MODULE autouse_not_expandable_test ----
(* The rewriting that the pragmas ask for is not possible: this fails, and the
   other proofs are checked. *)
EXTENDS TLAPS
VARIABLE x
THEOREM ASSUME NEW ACTION A, ENABLED A PROVE x = x
  BY AutoUSE, ExpandENABLED
THEOREM x = x
  OBVIOUS
====
result: 0
stderr: 1/4 obligations failed
