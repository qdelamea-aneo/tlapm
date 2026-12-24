---- MODULE tquant_pace_always_stutter_stest ----
(* The disjunct t is missing: every step must leave x unchanged.
   The theorem is false: x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ x' = x]_<<t, x>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
