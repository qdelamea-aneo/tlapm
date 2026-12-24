---- MODULE tquant_history_changes_other_stest ----
(* The conjunct ~UNCHANGED y is about y, which is not in the subscript
   <<h, x>>.  A step that changes x and not y changes <<h, x>> and does
   not satisfy the action.
   The theorem is false: x = 0, 1, 1, 1, ... and y always 0. *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][~UNCHANGED y /\ h' = h]_<<h, x>>
BY EEHistory
====
