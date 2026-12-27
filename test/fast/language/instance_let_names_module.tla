---- MODULE instance_let_names_module ----
(* This module is not a test. *)
EXTENDS Naturals, instance_let_names_module_first
CONSTANT c
ASSUME Q == c = 1
LOCAL L(x) == <<x, c>>
LOCAL N == D
E == <<Q, 5>>
G == <<D, N, L(6)>>
F(x) == IF Q THEN x ELSE 0
r[x \in {1, 2}] == IF x = 1 THEN 7 ELSE r[1]
W == <<r, 5>>
====
