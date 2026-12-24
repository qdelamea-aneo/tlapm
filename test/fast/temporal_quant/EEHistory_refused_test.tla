---- MODULE EEHistory_refused_test ----
(* Uses of EEHistory that are refused although the theorems are true (as
   far as we know): the rule accepts one shape, with conditions that are
   simple to check.  Each theorem below has exactly one obligation, which
   must fail. *)
EXTENDS TLAPS
VARIABLES x, y

(* h under ENABLED *)
THEOREM R1 == \EE h : (h = 0) /\ [][x' # x /\ h' = ENABLED (h' # h)]_<<h, x>>
BY EEHistory

(* the state function v mentions h *)
THEOREM R2 == \EE h : (h = 0) /\ [][<<x, h>>' # <<x, h>> /\ h' = h]_<<h, <<x, h>>>>
BY EEHistory

(* a conjunct of the action that is neither the update nor "v changes"
   (ENABLED (x' # x) is true in every state) *)
THEOREM R3 == \EE h : (h = 0) /\ [][ENABLED (x' # x) /\ h' = x]_<<h, x>>
BY EEHistory

(* the primes are distributed over the tuple *)
THEOREM R4 == \EE h : (h = 0) /\ [][<<x', y'>> # <<x, y>> /\ h' = x]_<<h, x, y>>
BY EEHistory

(* the initial condition is not an equation for h *)
THEOREM R5 == \EE h : (h \in {0}) /\ [][x' # x /\ h' = x]_<<h, x>>
BY EEHistory

(* the subscript is not a tuple <<h, v>> *)
THEOREM R7 == \EE h : (h = 0) /\ [][h' = x]_h
BY EEHistory

(* an additional conjunct *)
THEOREM R6 == \EE h : (h = 0) /\ [][x' # x /\ h' = x]_<<h, x>> /\ [](x = x)
BY EEHistory

====
stderr: 7/[0-9]+ obligations failed
