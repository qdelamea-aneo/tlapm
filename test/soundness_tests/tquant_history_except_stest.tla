---- MODULE tquant_history_except_stest ----
(* h' is hidden in a primed EXCEPT expression:
   [[a |-> 0] EXCEPT !.a = h]'.a is h'.
   h' = IF h' = 0 THEN 1 ELSE 0 has no solution.
   The theorem is false for any behavior in which x changes. *)
EXTENDS TLAPS
VARIABLE x

THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = IF [[a |-> 0] EXCEPT !.a = h]'.a = 0
                                THEN 1 ELSE 0]_<<h, x>>
BY EEHistory
====
