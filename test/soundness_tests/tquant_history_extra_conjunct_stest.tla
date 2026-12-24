---- MODULE tquant_history_extra_conjunct_stest ----
(* The action has, besides the update of h, the conjunct x' = x, which is
   not "x changes".  A step that changes x changes <<h, x>> and would
   have to satisfy x' = x.
   The theorem is false: x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][h' = h /\ x' = x]_<<h, x>>
BY EEHistory
====
