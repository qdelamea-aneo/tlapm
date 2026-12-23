---- MODULE tquant_history_choose_stest ----
(* h' is hidden in a CHOOSE: (CHOOSE z : z = h') is h'.
   h' = IF h' = 0 THEN 1 ELSE 0 has no solution.
   The theorem is false for any behavior in which x changes. *)
EXTENDS TLAPS
VARIABLE x

THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = IF (CHOOSE z : z = h') = 0
                                THEN 1 ELSE 0]_<<h, x>>
BY EEHistory
====
