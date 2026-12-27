---- MODULE instance_let_recursive_function_module ----
(* This module is not a test. *)
EXTENDS Naturals
f[x \in {1, 2}] == IF x = 1 THEN 7 ELSE f[1]
====
