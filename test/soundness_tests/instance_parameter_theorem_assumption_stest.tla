---- MODULE instance_parameter_theorem_assumption_stest ----
(* The theorem T of the instance needs the assumption e = 0. *)
EXTENDS TLAPS
---- MODULE M ----
CONSTANTS c, P(_)
VARIABLE x
ASSUME Hc == c = 0
THEOREM T == P(x)
  PROOF OMITTED
====
CONSTANTS e, P(_)
VARIABLE y
K(a) == INSTANCE M WITH c <- e, x <- a
THEOREM P(y)
  BY K(y)!T
====
