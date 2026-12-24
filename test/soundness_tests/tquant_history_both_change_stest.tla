---- MODULE tquant_history_both_change_stest ----
(* Two conjuncts say that x changes and that y changes; "<<x, y>> changes"
   is weaker.  A step that changes y and not x changes the subscript and
   does not satisfy the action.
   The theorem is false: y = 0, 1, 1, 1, ... and x always 0. *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][~(x' = x) /\ ~(y' = y) /\ h' = h]_<<h, x, y>>
BY EEHistory
====
