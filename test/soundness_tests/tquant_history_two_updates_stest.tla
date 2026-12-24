---- MODULE tquant_history_two_updates_stest ----
(* Two updates of h, which contradict each other: no step may change
   <<h, x>>.
   The theorem is false: x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][h' = 0 /\ h' = 1]_<<h, x>>
BY EEHistory
====
