---- MODULE Refinement_test ----
(* A refinement with a state function as the witness of the hidden
   variable: x alternates between FALSE and TRUE; the high-level
   specification has a hidden variable q that is always the complement
   of x.  The witness for q is ~x. *)
EXTENDS TLAPS
VARIABLE x

Spec == x = FALSE /\ [][x' = ~x]_x

High(q) == /\ x = FALSE /\ q = TRUE
           /\ [][x' = ~x /\ q' = ~q]_<<x, q>>

THEOREM Refines == Spec => \EE q : High(q)
<1>1. ASSUME NEW VARIABLE q PROVE Spec /\ [](q = ~x) => High(q)
  <2>1. x = FALSE /\ q = ~x => x = FALSE /\ q = TRUE  OBVIOUS
  <2>2. q = ~x /\ (q = ~x)' /\ [x' = ~x]_x => [x' = ~x /\ q' = ~q]_<<x, q>>
    OBVIOUS
  <2> QED BY <2>1, <2>2, PTL DEF Spec, High
<1> QED BY <1>1, EEIntro
====
stderr: All [0-9]+ obligations proved
