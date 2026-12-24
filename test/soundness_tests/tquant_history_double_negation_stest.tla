---- MODULE tquant_history_double_negation_stest ----
(* The conjunct ~(x' # x) says that x does NOT change.  A step that
   changes x changes <<h, x>> and would have to leave x unchanged.
   The theorem is false: x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][~(x' # x) /\ h' = h]_<<h, x>>
BY EEHistory
====
