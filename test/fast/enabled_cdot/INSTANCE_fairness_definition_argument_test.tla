---- MODULE INSTANCE_fairness_definition_argument_test ----
(* WF in a definition whose argument is an action.  When the module is
   instantiated, the definition is expanded in D, and the ENABLED of WF binds
   the next value of the variable of the instantiated module. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE x
Live(A) == WF_x(A)
D == Live(x' # x)
THEOREM TM == D => []<><<x' # x>>_x
  <1>1. ENABLED <<x' # x>>_x  BY ExpandENABLED
  <1>q. QED BY <1>1, PTL DEF D, Live
====

VARIABLE y
I == INSTANCE M WITH x <- y

THEOREM I!D => []<><<y' # y>>_y
  BY I!TM
====
stderr: All [0-9]+ obligations proved
nostderr: obligations failed
