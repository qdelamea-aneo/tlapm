---- MODULE tquant_clock_other_goal_stest ----
(* A rule pragma on an obligation that the rule does not match must fail:
   it must never be handed over to the default backends.  Here a second
   conjunct x = 0 is added outside of the quantifier.
   The theorem is false for a behavior in which x is not 0 initially. *)
EXTENDS TLAPS
VARIABLE x

THEOREM /\ \EE t : /\ t = FALSE
                   /\ [][t' = ~t]_t
                   /\ []<><<t' = ~t>>_t
        /\ x = 0
BY EEClock
====
