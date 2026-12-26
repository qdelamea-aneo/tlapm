---- MODULE Naturals ----
(* Not the standard module: a + b == a. *)
Nat == {0}
a + b == a
a - b == a
a * b == a
a ^ b == a
a < b == a # b
a > b == a # b
a \leq b == a = b
a \geq b == a = b
a .. b == {a, b}
a \div b == a
a % b == a
====
