---- MODULE instance_let_recursive_function_parameter_module ----
(* This module is not a test. *)
EXTENDS Naturals
CONSTANT c
f[x \in {1, 2}] == IF x = 1 THEN c ELSE f[1]
====
