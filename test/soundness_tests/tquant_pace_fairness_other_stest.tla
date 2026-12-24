---- MODULE tquant_pace_fairness_other_stest ----
(* The fairness condition is about x: x would have to change infinitely
   often.
   The theorem is false: x = 0 forever. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
              /\ []<><<t' = ~t>>_x
BY EEPace
====
