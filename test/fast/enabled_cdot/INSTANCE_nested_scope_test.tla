---- MODULE INSTANCE_nested_scope_test ----
(* An ENABLED of an instantiated module inside the scope of ENABLED or
   \cdot: under a prime and in the second argument of \cdot its variables
   are bound by the operator around it.  Inner!En is equivalent to x = 0. *)
EXTENDS TLAPS

---- MODULE Inner ----
VARIABLE x
En == ENABLED (x' # x /\ x = 0)
\* in the module itself: F is ENABLED (x' = 0 /\ x' = 1)
F == ENABLED (En' /\ x' = 1)
G == ENABLED (En' /\ x' = 0)
====

---- MODULE Mid ----
VARIABLE x
I0 == INSTANCE Inner
\* through an instance of the module
F == ENABLED ((I0!En)' /\ x' = 1)
G == ENABLED ((I0!En)' /\ x' = 0)
====

VARIABLE y
I0 == INSTANCE Inner WITH x <- y
I1 == INSTANCE Mid WITH x <- y

THEOREM I0!En <=> (y = 0)
BY ExpandENABLED DEF I0!En

\* written here
THEOREM ENABLED ((I0!En)')
BY ExpandENABLED DEF I0!En
THEOREM ~ ENABLED ((I0!En)' /\ y' = 1)
BY ExpandENABLED DEF I0!En
THEOREM ENABLED ((I0!En)' /\ y' = 0)
BY ExpandENABLED DEF I0!En
THEOREM ENABLED (I0!En /\ y' = 1) <=> (y = 0)
BY ExpandENABLED DEF I0!En
THEOREM ((y' = 0) \cdot (I0!En /\ y' = y)) <=> (y' = 0)
BY ExpandENABLED, ExpandCdot DEF I0!En
THEOREM ((y' = 1) \cdot (I0!En /\ y' = y)) <=> FALSE
BY ExpandENABLED, ExpandCdot DEF I0!En
THEOREM ((I0!En /\ y' = 1) \cdot (y' = y)) <=> (y = 0 /\ y' = 1)
BY ExpandENABLED, ExpandCdot DEF I0!En

\* in the instantiated module
THEOREM ~I0!F /\ I0!G
BY ExpandENABLED DEF I0!F, I0!G

\* in a module that instantiates the module, and is instantiated here
THEOREM ~I1!F /\ I1!G
BY ExpandENABLED DEF I1!F, I1!G, I1!I0!En
====
