---- MODULE instance_let_function_stest ----
(* A function defined by a LET in an instantiated module.  I!D is {y}.  The
   function was instantiated as [i \in {z} |-> i], with the next declaration in
   place of the variable.  Bad is false for y = 0, z = 1. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLES x, w
D == LET q == [i \in {x} |-> i] IN DOMAIN q
THEOREM TM == D = {x} BY DEF D
====

VARIABLES y, z
I == INSTANCE M WITH x <- y, w <- z
THEOREM L == I!D = {z} BY DEF I!D
THEOREM Bad == y = z BY L, I!TM
====
