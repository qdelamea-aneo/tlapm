---- MODULE tquant_eeintro_implication_nested_stest ----
(* EEIntro with a usable implication whose antecedent is an implication:
   (A => F(v)) => F(v), with A valid, is valid, and its antecedent
   A => F(v) is not a usable fact although A is.
   The theorem is false: x = 1 forever; no h is always equal to x and
   to 0. *)
EXTENDS TLAPS
VARIABLES x, v
F(h) == [](h = x) /\ [](h = 0)
A == [](v = v)
THEOREM \EE h : F(h)
<1>1. v = v  OBVIOUS
<1>2. A  BY <1>1, PTL DEF A
<1>3. (A => F(v)) => F(v)  BY <1>2, PTL
<1> QED BY <1>2, <1>3, EEIntro
====
