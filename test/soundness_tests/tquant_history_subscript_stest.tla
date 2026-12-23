---- MODULE tquant_history_subscript_stest ----
(* h' is hidden in [FALSE]_h, which is h' = h.  The action requires
     h' = IF h' = h THEN (a value different from h) ELSE h,
   which has no solution.
   The theorem is false for any behavior in which x changes. *)
EXTENDS TLAPS
VARIABLE x

THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = IF [FALSE]_h
                                THEN (IF h = 0 THEN 1 ELSE 0) ELSE h]_<<h, x>>
BY EEHistory
====
