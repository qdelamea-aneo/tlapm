---- MODULE WrapFairInner ----
(* Auxiliary module of the tests *wrapper*_stest.tla. *)
VARIABLE x
Fair == WF_x(x' = ~x)
====
