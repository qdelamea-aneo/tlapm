---- MODULE Witness_message_test ----
(* After a WITNESS step with a term that is not a constant, tlapm marks
   the witness in the goal: a marked term keeps its value in the current
   state, also under a prime.  The rules refuse it.  (The theorem is false,
   and the rule step must fail: y is not a constant.) *)
EXTENDS TLAPS
VARIABLES y, z

THEOREM \E k : \EE x : [](x = k) /\ [](x = y)
<1> WITNESS y
<1>1. ASSUME NEW VARIABLE x, [](x = y) PROVE [](x = y) /\ [](x = y)
  BY <1>1, PTL
<1> QED BY <1>1, EEIntro
====
parser: tlapm
stderr: The rule EEIntro does not apply
stderr: introduced by a WITNESS step that is not a constant
