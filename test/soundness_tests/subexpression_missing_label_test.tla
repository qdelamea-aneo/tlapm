---- MODULE subexpression_missing_label_test ----
(* D has no label foo: SANY refuses this module. *)
EXTENDS TLAPS
D(x) == lab :: x = 1
THEOREM D!foo(1) = D!foo(1)
  OBVIOUS
====
parser: tlapm
result: 3
stderr: Could not find label foo
