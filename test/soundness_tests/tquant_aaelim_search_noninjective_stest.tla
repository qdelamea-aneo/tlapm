---- MODULE tquant_aaelim_search_noninjective_stest ----
(* Many declared variables.  The goal is the body of the \AA formula with
   b1 and b2 replaced by the SAME variable v, which is not an instance.
   The theorem is false: the assumption is true for every behavior
   (b1' # b2' is possible for different variables), and
   ENABLED (v' # v') is false. *)
EXTENDS TLAPS
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM ASSUME NEW VARIABLE v, NEW VARIABLE w, NEW VARIABLE u,
               \AA b1, b2, b3 : ENABLED (b1' # b2') /\ [](b3 = b3)
        PROVE  ENABLED (v' # v') /\ [](w = w)
BY AAElim
====
