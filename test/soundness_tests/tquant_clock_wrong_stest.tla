---- MODULE tquant_clock_wrong_stest ----
(* Not the clock formula: <<t' = t>>_t is FALSE, so []<><<t' = t>>_t is
   false for every behavior. *)
EXTENDS TLAPS
VARIABLE x

THEOREM \EE t : /\ t = FALSE
                /\ [][t' = ~t]_t
                /\ []<><<t' = t>>_t
BY EEClock
====
