---- MODULE tquant_history_operator_param_stest ----
(* The new value applies an ACTION operator parameter to h.  With the
   instance Op(a) <- IF a' = 0 THEN 1 ELSE 0 the action requires
   h' = IF h' = 0 THEN 1 ELSE 0, which has no solution.
   That instance of the theorem is false for any behavior in which x
   changes. *)
EXTENDS TLAPS
VARIABLE x

THEOREM ASSUME NEW ACTION Op(_)
        PROVE  \EE h : /\ h = 0
                       /\ [][x' # x /\ h' = Op(h)]_<<h, x>>
BY EEHistory
====
