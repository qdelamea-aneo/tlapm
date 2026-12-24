---- MODULE tquant_history_not_equal_other_stest ----
(* The conjunct ~(x' = y) is not "x changes".  A step that changes x to
   the value of y changes <<h, x>> and does not satisfy the action.
   The theorem is false: y always 1 and x = 0, 1, 1, 1, ... *)
EXTENDS TLAPS, Naturals
VARIABLES x, y

THEOREM \EE h : (h = 0) /\ [][~(x' = y) /\ h' = h]_<<h, x>>
BY EEHistory
====
