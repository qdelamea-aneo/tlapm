---- MODULE case_other_string_stest ----
(* The condition is a string, which is not known to be TRUE, and not OTHER. *)
EXTENDS TLAPS
THEOREM (CASE "$Other" -> 1) = 1
  OBVIOUS
====
