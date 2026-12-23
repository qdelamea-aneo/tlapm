---- MODULE EEClock_test ----
(* The rule EEClock. *)
EXTENDS TLAPS
VARIABLE x

THEOREM C1 == \EE t : (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t
BY EEClock

Clock(t) == /\ []<><<(~t) = t'>>_t
            /\ FALSE = t
            /\ [][t' = ~t]_t
THEOREM C2 == \EE c : Clock(c)
BY EEClock

THEOREM C3 == [](x = 0) => \EE c : Clock(c)
BY EEClock
====
stderr: All [0-9]+ obligations proved
