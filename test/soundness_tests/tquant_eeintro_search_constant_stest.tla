---- MODULE tquant_eeintro_search_constant_stest ----
(* The only identifier for which the body is a usable fact is the
   CONSTANT c, and a witness must be a VARIABLE.
   The theorem is false when c = 0: then c' # 0 is false (the prime of a
   constant is the constant), so the assumptions hold, while h' # 0 is
   possible for every variable h. *)
EXTENDS TLAPS
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM ASSUME NEW CONSTANT c, NEW VARIABLE v, c = 0, ~ENABLED (c' # 0), [](v = 0)
        PROVE  \EE h1, h2 : ~ENABLED (h1' # 0) /\ [](h2 = 0)
BY EEIntro
====
