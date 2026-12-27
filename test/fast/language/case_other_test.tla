---- MODULE case_other_test ----
EXTENDS TLAPS
F(x) == CASE x = 1 -> "$Other" [] OTHER -> "b"
THEOREM F(1) = "$Other"
  BY DEF F
THEOREM F(2) = "b"
  BY DEF F
THEOREM (CASE "$Other" -> 1 [] TRUE -> 1 [] OTHER -> 2) = 1
  OBVIOUS
====
nostderr: status:failed
