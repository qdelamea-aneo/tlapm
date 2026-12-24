---- MODULE tquant_pace_conjunction_stest ----
(* t /\ x' = x instead of t \/ x' = x: no step is possible from
   t = FALSE.
   The theorem is false of every behavior: t never changes, so that
   []<><<t' = ~t>>_t is false.  Counter-model: x = 0 forever. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t /\ x' = x)]_<<t, x>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
