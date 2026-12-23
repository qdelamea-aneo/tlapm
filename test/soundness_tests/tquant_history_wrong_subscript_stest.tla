---- MODULE tquant_history_wrong_subscript_stest ----
(* The subscript is <<h, x>> but the action requires y' # y: a step that
   changes x and not y cannot be taken.
   The theorem is false for a behavior in which x changes while y does
   not. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE h : /\ h = 0
                /\ [][y' # y /\ h' = x]_<<h, x>>
BY EEHistory
====
