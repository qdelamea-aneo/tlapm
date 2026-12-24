---- MODULE tquant_history_self_update_stest ----
(* The update without the conjunct "v changes"; the new value mentions
   h'.  No value of h' satisfies h' = IF h' = 0 THEN 1 ELSE 0, so that no
   step may change <<h, x>>.
   The theorem is false: x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][h' = (IF h' = 0 THEN 1 ELSE 0)]_<<h, x>>
BY EEHistory
====
