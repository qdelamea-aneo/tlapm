---- MODULE tquant_pace_no_tick_stest ----
(* t' = t instead of t' = ~t in the action: t can never change.
   The theorem is false of every behavior.  Counter-model: x = 0 forever. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = t /\ (t \/ x' = x)]_<<t, x>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
