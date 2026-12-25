---- MODULE prime_operator_leibniz_test ----
(* The prime of an application is applied to the arguments at the positions
   where the operator is a function of the value of the argument. *)
EXTENDS TLAPS, Integers
VARIABLE z
G(p) == p + 1
D(p, q) == ENABLED (p' # p) /\ q = 1

THEOREM z' = 5 => G(z)' = G(5)  OBVIOUS
THEOREM z' = 1 /\ D(3, z)' => D(3, 1)'  OBVIOUS
THEOREM D(z, z)' => D(z, z)'  OBVIOUS
THEOREM z' = z /\ G(z) = 3 => G(z)' = 3  OBVIOUS
THEOREM ASSUME NEW STATE P(_), P(3)' PROVE P(3)'  OBVIOUS
THEOREM ASSUME NEW STATE P(_), P(z)' PROVE P(z)'  OBVIOUS
====
stderr: All 6 obligations proved
