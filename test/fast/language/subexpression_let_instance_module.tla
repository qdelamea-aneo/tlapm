---- MODULE subexpression_let_instance_module ----
CONSTANT c
B == c
A == <<B, 1>>
W == <<A, 2>>
F(p) == <<B, p>>
T == LET d == <<c, B>> IN <<d, 2>>
====
