---- MODULE INSTANCE_second_order_test ----
(* Operators of an instantiated module with a parameter in the scope of
   ENABLED, passed to second-order operators.  Inside the module the
   operator binds the variables of the argument together with its own
   (D(x) is FALSE); an application written here, I!D(y), binds the y' of the
   argument and the renamed x' separately (TRUE). *)
EXTENDS TLAPS

---- MODULE Inner ----
EXTENDS TLAPS
VARIABLES x, w
D(p) == ENABLED (x' = 0 /\ p' = 1)
Two(Op(_)) == Op(x) /\ Op(w)
G(Op(_), v) == Op(v)
E1 == Two(D)
E2 == G(D, x)
E3(Op(_)) == Op(x)
E4 == E3(D)
E5 == G(LAMBDA u : ENABLED (x' = 0 /\ u' = 1), x)
E6 == ENABLED (Two(LAMBDA u : D(u)) /\ x' = 0)
THEOREM T1 == ~E1 /\ ~E2 /\ ~E4 /\ ~E5 /\ ~E6
BY ExpandENABLED DEF E1, E2, E3, E4, E5, E6, Two, G, D
====

VARIABLES y, z
I == INSTANCE Inner WITH x <- y, w <- z

THEOREM ~I!E1 /\ ~I!E2 /\ ~I!E4 /\ ~I!E5 /\ ~I!E6
BY I!T1
THEOREM ~I!E1 /\ ~I!E2 /\ ~I!E4 /\ ~I!E5 /\ ~I!E6
BY ExpandENABLED DEF I!E1, I!E2, I!E4, I!E5, I!E6
THEOREM I!E3(I!D)
BY ExpandENABLED DEF I!E3, I!D
THEOREM I!G(I!D, y)
BY ExpandENABLED DEF I!G, I!D
THEOREM I!Two(I!D)
BY ExpandENABLED DEF I!Two, I!D
====
