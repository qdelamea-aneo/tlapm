---- MODULE tquant_eeintro_implication_missing_stest ----
(* EEIntro with a usable implication: the conclusion of the fact <1>1 is
   the instance of the body, but one of its antecedents, [](v = 0), is
   neither a usable fact nor an antecedent of the goal.
   The theorem is false: x = 1 and v = 1 forever.  [](v = x) holds, and no
   h is always equal to x and to 0.
   Step <1>1 is valid. *)
EXTENDS TLAPS
VARIABLES x, v
F(h) == [](h = x) /\ [](h = 0)
THEOREM [](v = x) => \EE h : F(h)
<1>1. [](v = x) /\ [](v = 0) => F(v)  BY PTL DEF F
<1> QED BY <1>1, EEIntro
====
