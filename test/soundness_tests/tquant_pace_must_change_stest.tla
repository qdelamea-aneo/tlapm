---- MODULE tquant_pace_must_change_stest ----
(* x' # x instead of x' = x: t can leave FALSE only in a step that
   changes x, and t must change infinitely often.
   The theorem is false: x = 0 forever. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ x' # x)]_<<t, x>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
