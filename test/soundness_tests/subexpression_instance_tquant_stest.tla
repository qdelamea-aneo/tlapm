---- MODULE subexpression_instance_tquant_stest ----
(* The body of I!A is about I!B, that is y = 1, and not about B. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
VARIABLE q
B == q = 1
A == (\EE h : B /\ [](h = q)) /\ TRUE
====
---- MODULE Outer ----
EXTENDS Inner
VARIABLE y
I == INSTANCE Inner WITH q <- y
THEOREM I!A!1 => q = 1
<1>1. ASSUME NEW VARIABLE h PROVE B /\ [](h = y) => q = 1
  BY DEF B
<1> QED
  BY <1>1, EEElim
====
====
