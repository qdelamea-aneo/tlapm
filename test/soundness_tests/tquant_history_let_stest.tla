---- MODULE tquant_history_let_stest ----
(* h' is hidden in a LET definition.
   h' = IF h' = 0 THEN 1 ELSE 0 has no solution.
   The theorem is false for any behavior in which x changes. *)
EXTENDS TLAPS
VARIABLE x

THEOREM \EE h : /\ h = 0
                /\ [][/\ x' # x
                      /\ h' = LET n == h'
                                  f(a) == IF a = 0 THEN 1 ELSE 0
                              IN  f(n)]_<<h, x>>
BY EEHistory
====
