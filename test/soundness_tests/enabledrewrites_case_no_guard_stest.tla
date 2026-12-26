---- MODULE enabledrewrites_case_no_guard_stest ----
(* No guard need be true. Then the value of the CASE need not be Boolean. *)
EXTENDS TLAPS
VARIABLE x

THEOREM (ENABLED (CASE x = 0 -> x' = 0)) = (CASE x = 0 -> ENABLED (x' = 0))
  BY ENABLEDrewrites
====
