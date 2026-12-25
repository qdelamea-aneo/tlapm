---- MODULE instance_fairness_definition_subscript_stest ----
(* As instance_fairness_definition_argument_stest, with SF and a state-level
   argument. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLES x
Live(v) == SF_v(v' # v)
D == Live(x)
G(A) == [][A]_x /\ WF_x(A)
Sp == G(x' # x)
TA(P) == []P
D3 == TA(ENABLED (x' # x))
THEOREM TM == D => []<><<x' # x>>_x
  <1>1. ENABLED <<x' # x>>_x BY ExpandENABLED
  <1>q. QED BY <1>1, PTL DEF D, Live
====

VARIABLE y
I == INSTANCE M WITH x <- y \ y
THEOREM L1 == ~ENABLED <<(y \ y)' # y \ y>>_(y \ y) BY ExpandENABLED
THEOREM L2 == I!D BY L1, PTL DEF I!D
THEOREM L3 == ~<<(y \ y)' # y \ y>>_(y \ y) OBVIOUS
THEOREM Bad == FALSE BY L2, I!TM, L3, PTL
====
