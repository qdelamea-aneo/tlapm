---- MODULE subexpression_instance_local_module ----
(* This module is not a test. *)
LOCAL INSTANCE Naturals
R == 1
LOCAL H(x) == <<x, 5>>
D == <<1 + 2, R, H(7)>>
====
