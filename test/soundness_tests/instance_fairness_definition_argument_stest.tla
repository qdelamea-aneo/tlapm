---- MODULE instance_fairness_definition_argument_stest ----
(* WF in a definition that is expanded because of its argument when the
   module is instantiated.  I!D: its ENABLED binds the next value of
   the variable x of M, so it is TRUE in every state, whereas no step changes
   y \ y; I!D is FALSE.  WF was instantiated as WF_(y \ y)((y \ y)' # y \ y),
   and the theorem FALSE was proved. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE x
Live(A) == WF_x(A)
D == Live(x' # x)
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
