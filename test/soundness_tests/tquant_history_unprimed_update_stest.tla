---- MODULE tquant_history_unprimed_update_stest ----
(* The only conjunct of the action is x' = h: an equation for the
   unprimed h, not the update h' = g.  The first step changes x, so it
   must satisfy x' = h with h = 0.
   The theorem is false: x = 1, 2, 2, 2, ... *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][x' = h]_<<h, x>>
BY EEHistory
====
