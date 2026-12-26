---- MODULE fingerprint_hidden_def_test ----
(* The level of a hidden definition is that of its body after the expansion
of the definitions that the step names.  The first step proves D' = D with the
expansion of S; without it, and for B, which is x, this is not proved.
*)

EXTENDS TLAPS

VARIABLE x

S(op(_), b) == op(b)
D == S(LAMBDA u : 0, x)
B == x

THEOREM D' = D
BY DEF S

THEOREM D' = D
OBVIOUS

THEOREM Wrong == B' = B
OBVIOUS

THEOREM FALSE
<1>1. x' # x => FALSE
  BY Wrong DEF B
<1>2. (ENABLED (x' # x)) => ENABLED FALSE
  BY <1>1, ENABLEDrules
<1>3. QED
  BY <1>2, ExpandENABLED

====================================
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 2/11 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 2/11 obligations failed
