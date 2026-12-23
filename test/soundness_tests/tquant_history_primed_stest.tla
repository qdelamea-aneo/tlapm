---- MODULE tquant_history_primed_stest ----
(* The new value of the history variable mentions h': it is not a
   definition of h' at all.  h' = IF h' = 0 THEN 1 ELSE 0 has no solution.
   The theorem is false for any behavior in which x changes. *)
EXTENDS TLAPS
VARIABLE x

THEOREM \EE h : /\ h = 0
                /\ [][x' # x /\ h' = IF h' = 0 THEN 1 ELSE 0]_<<h, x>>
BY EEHistory
====
