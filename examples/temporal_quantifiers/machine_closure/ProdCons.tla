------------------------------ MODULE ProdCons ------------------------------
(***************************************************************************)
(* A specification written in the usual way, with declared variables: a    *)
(* producer and a consumer share a one-place buffer; p counts the items    *)
(* produced, q the items consumed.  Put is enabled when the buffer is      *)
(* empty (p = q), Get when it is full.  Only the consumer is fair.         *)
(* Its machine closure is proved in the module ProdConsMC.                 *)
(***************************************************************************)
EXTENDS Naturals
VARIABLES p, q
vars == <<p, q>>
Init == p = 0 /\ q = 0
Put  == p = q /\ p' = p + 1 /\ q' = q
Get  == p # q /\ q' = q + 1 /\ p' = p
Next == Put \/ Get
Safe == Init /\ [][Next]_vars
Fair == WF_vars(Get)
Spec == Safe /\ Fair
=============================================================================
