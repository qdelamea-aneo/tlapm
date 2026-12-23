---- MODULE tquant_history_initial_stest ----
(* The initial value mentions h: h = IF h = 0 THEN 1 ELSE 0 has no
   solution.  The theorem is false for every behavior. *)
EXTENDS TLAPS
VARIABLE x

THEOREM \EE h : /\ h = IF h = 0 THEN 1 ELSE 0
                /\ [][x' # x /\ h' = h]_<<h, x>>
BY EEHistory
====
