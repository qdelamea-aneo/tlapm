---- MODULE tquant_pace_eventually_stops_stest ----
(* <>[]t instead of the fairness condition: once t stays TRUE, a step
   that changes x would have to change t.
   The theorem is false: x = 0, 1, 2, 3, ... *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
              /\ <>[]t
BY EEPace
====
