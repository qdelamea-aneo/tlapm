---- MODULE EEHistory_refused_level_test ----
(* EEHistory: the new value is not an action (it contains a temporal
   formula); the initial value is not a state function.  (SANY rejects
   the module.) *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM R1 == \EE h : (h = 0) /\ [][x' # x /\ h' = [](x = 0)]_<<h, x>>
BY EEHistory

THEOREM R2 == \EE h : (h = x') /\ [][x' # x /\ h' = x]_<<h, x>>
BY EEHistory
====
parser: tlapm
stderr: 2/[0-9]+ obligations failed
