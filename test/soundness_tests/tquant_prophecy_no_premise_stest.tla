---- MODULE tquant_prophecy_no_premise_stest ----
(* The premise "every step that changes y can be predicted" is missing.
   The theorem is false for a behavior in which y becomes 2: the
   consequent requires p = y' with p \in {0, 1}. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \EE p : /\ p \in {0, 1}
                /\ [][y' # y /\ p = y' /\ p' \in {0, 1}]_<<p, y>>
BY EEProphecy
====
