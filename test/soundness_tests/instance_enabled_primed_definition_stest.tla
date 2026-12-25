---- MODULE instance_enabled_primed_definition_stest ----
(* A definition with ENABLED, primed inside another ENABLED of the same
   module, which is then instantiated.  En is equivalent to x = 0, so F is
   ENABLED (x' = 0 /\ x' = 1), that is FALSE, and so is I!F.  When the module
   was instantiated, En was expanded to its rewritten form in F, and the x of
   that form was not bound by the ENABLED of F.  Wrong is false in a state
   with y = 0. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLE x
En == ENABLED (x' # x /\ x = 0)
F == ENABLED (En' /\ x' = 1)
====

VARIABLE y
I == INSTANCE M WITH x <- y

THEOREM Wrong == I!F <=> (y = 0)
BY ExpandENABLED DEF I!F
====
