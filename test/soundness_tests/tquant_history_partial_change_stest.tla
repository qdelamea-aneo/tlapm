---- MODULE tquant_history_partial_change_stest ----
(* The conjunct ~UNCHANGED x says that x changes, but the subscript is
   <<h, x, y>>: a step that changes y and not x changes the subscript and
   does not satisfy the action.
   The theorem is false: y = 0, 1, 1, 1, ... and x always 0. *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][~UNCHANGED x /\ h' = h]_<<h, x, y>>
BY EEHistory
====
