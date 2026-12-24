---- MODULE InstTimeTemporal ----
(* A module with a variable for the instance_time_*_test.tla tests. *)
EXTENDS TLAPS
CONSTANT n
VARIABLE v
THEOREM Stable == ASSUME n = 0, [](n = 0 => v = 0) PROVE [](v = 0)
BY PTL
THEOREM Nested == ASSUME n = 0, ASSUME n = 0 PROVE [](v = 0) PROVE [](v = 0)
BY PTL
====
