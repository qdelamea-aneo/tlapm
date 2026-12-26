---- MODULE subexpression_box_action_stest ----
(* B!1 is the action [x' = 1]_y, not x' = 1. *)
VARIABLES x, y
B == [][x' = 1]_y
THEOREM B!1 => x' = 1
OBVIOUS
====
