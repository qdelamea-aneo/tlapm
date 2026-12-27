---- MODULE fingerprint_order_test ----
(* In both theorems step <1>2 is about a hidden definition and a variable w.
In the first one the definition is before the declaration of w and cannot
mention it, in the second one it is w.  The second step <1>2 is false.

The parser SANY gives no obligation for a step in which the name w would have
two meanings.
*)

EXTENDS TLAPS

VARIABLE z
D == z

THEOREM ASSUME NEW VARIABLE w PROVE ENABLED (w' # D')
<1>1. ASSUME NEW VARIABLE w PROVE ENABLED (w' # D')
  BY ExpandENABLED DEF D
<1>2. ENABLED (w' # D')
  BY <1>1, PTL
<1> QED BY <1>2

THEOREM ASSUME NEW VARIABLE w PROVE FALSE
<1> DEFINE Z == w
<1> HIDE DEF Z
<1>1. ASSUME NEW VARIABLE w PROVE ENABLED (w' # Z')
  BY ExpandENABLED DEF Z
<1>2. ENABLED (w' # Z')
  BY <1>1, PTL
<1>3. ~ ENABLED (w' # w')
  BY ExpandENABLED
<1> QED BY <1>2, <1>3 DEF Z

====================================
sany-rejects: is not the one that has this name here
command: rm -rf .tlacache/${FILE}ps
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/17 obligations failed
command: ${TLAPM} --toolbox 0 0 --threads 1 ${FILE}
stderr: 1/17 obligations failed
