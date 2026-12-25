---- MODULE instance_let_function_test ----
(* Functions defined by a LET in an instantiated module, through one and two
   levels of INSTANCE. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLES x, w
D == LET q == [i \in {x} |-> <<i, w>>] IN DOMAIN q
E == LET q[i \in {x}] == <<i, w>> IN q
====

---- MODULE N ----
VARIABLES a, b
J == INSTANCE M WITH x <- a, w <- b
====

VARIABLES y, z
I == INSTANCE M WITH x <- y, w <- z
K == INSTANCE N WITH a <- y, b <- z

THEOREM I!D = {y}  BY DEF I!D
THEOREM K!J!D = {y}  BY DEF K!J!D
THEOREM I!E = [i \in {y} |-> <<i, z>>]  BY DEF I!E
THEOREM K!J!E = [i \in {y} |-> <<i, z>>]  BY DEF K!J!E
====
stderr: All 4 obligations proved
