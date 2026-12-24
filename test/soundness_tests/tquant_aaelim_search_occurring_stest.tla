---- MODULE tquant_aaelim_search_occurring_stest ----
(* Many declared variables.  The goal is the body of the \AA formula with
   b1 replaced by a1, which occurs in that formula: not an instance.
   The theorem is false: the assumption is true for every behavior, and
   ENABLED (a1' # a1') is false. *)
EXTENDS TLAPS
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM ASSUME NEW VARIABLE v, NEW VARIABLE w, NEW VARIABLE u,
               \AA b1, b2 : ENABLED (b1' # a1') /\ [](b2 = b2)
        PROVE  ENABLED (a1' # a1') /\ [](v = v)
BY AAElim
====
