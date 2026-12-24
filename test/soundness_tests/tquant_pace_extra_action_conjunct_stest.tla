---- MODULE tquant_pace_extra_action_conjunct_stest ----
(* A third conjunct in the action, which constrains the steps of x.
   The theorem is false: x = 0, 2, 2, 2, ... (x' = x + 1 fails). *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ x' = x) /\ [x' = x + 1]_x]_<<t, x>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
