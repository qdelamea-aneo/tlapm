---- MODULE tquant_eeintro_implication_circular_stest ----
(* EEIntro with a usable implication whose antecedent is its own
   conclusion: F(v) => F(v) is valid and yields nothing.
   The theorem is false: x = 1 forever; no h is always equal to x and
   to 0. *)
EXTENDS TLAPS
VARIABLES x, v
F(h) == [](h = x) /\ [](h = 0)
THEOREM \EE h : F(h)
<1>1. F(v) => F(v)  OBVIOUS
<1> QED BY <1>1, EEIntro
====
