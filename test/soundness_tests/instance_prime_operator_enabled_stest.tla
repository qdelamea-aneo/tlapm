---- MODULE instance_prime_operator_enabled_stest ----
(* As prime_operator_enabled_stest, for a definition of an instantiated
   module. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLE x
D(p) == ENABLED (x' = 0 /\ p' # p)
C(p) == (x' = 0) \cdot (x' = 1 /\ p = 5)
====

VARIABLES y, z
I == INSTANCE M WITH x <- y
THEOREM A == I!D(z)'
  <1>1. I!D(z) BY ExpandENABLED DEF I!D
  <1>q. QED BY <1>1, PTL
THEOREM B == ~ I!D(5)'
  <1>1. ~I!D(5) BY ExpandENABLED DEF I!D
  <1>q. QED BY <1>1, PTL
THEOREM C == z' = 5 => I!D(5)' BY A
THEOREM Bad == z' # 5 BY B, C
====
