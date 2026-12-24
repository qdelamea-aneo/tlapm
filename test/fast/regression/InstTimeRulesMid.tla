---- MODULE InstTimeRulesMid ----
(* A constant module that instantiates InstTimeRules, for the
   instance_time_*_test.tla tests. *)
EXTENDS Integers
CONSTANTS e, f
R == INSTANCE InstTimeRules WITH a <- e, b <- f
THEOREM Own == ASSUME ASSUME e = 1 PROVE f = 1 PROVE e = 1 => f = 1
OBVIOUS
====
