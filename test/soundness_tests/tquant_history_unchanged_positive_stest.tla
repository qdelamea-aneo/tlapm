---- MODULE tquant_history_unchanged_positive_stest ----
(* The conjunct UNCHANGED x is the opposite of "x changes".  A step that
   changes x changes <<h, x>> and would have to leave x unchanged.
   The theorem is false: x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][UNCHANGED x /\ h' = h]_<<h, x>>
BY EEHistory
====
