---- MODULE prime_operator_enabled_stest ----
(* D(z)' is not a function of the value of z': D(z) is ENABLED (z' # z), that
   is TRUE in every state, and D(5) is FALSE.  C is false for a step to a state
   with z = 5, and Bad is false in such a behavior. *)
EXTENDS TLAPS
VARIABLE z
D(p) == ENABLED (p' # p)
THEOREM A == D(z)'
  <1>1. D(z) BY ExpandENABLED DEF D
  <1>q. QED BY <1>1, PTL
THEOREM B == ~ D(5)'
  <1>1. ~D(5) BY ExpandENABLED DEF D
  <1>q. QED BY <1>1, PTL
THEOREM C == z' = 5 => D(5)' BY A
THEOREM Bad == z' # 5 BY B, C
====
