---- MODULE primed_declared_operator_stest ----
(* The value of P(z)' need not be a function of the value of z', for example if
   P(p) is ENABLED (p' # p): then P(z) is TRUE and P(5) is FALSE. *)
EXTENDS TLAPS, Integers
VARIABLE z
THEOREM ASSUME NEW STATE P(_), z' = 5, P(z)' PROVE P(5)'
  OBVIOUS
====
