---- MODULE tquant_eeintro_search_occurring_stest ----
(* Many declared variables.  The first conjunct of the body is a usable
   fact only for the witness a1, which occurs in the goal formula.
   The theorem is false: the assumptions hold when v is always 0, and
   ENABLED (h1' # a1') is true for a variable h1 other than a1. *)
EXTENDS TLAPS
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM ASSUME NEW VARIABLE v, NEW VARIABLE w, NEW VARIABLE u,
               [](v = 0), ~ENABLED (a1' # a1')
        PROVE  \EE h1, h2, h3 : ~ENABLED (h1' # a1') /\ [](h2 = 0) /\ [](h3 = 0)
BY EEIntro
====
