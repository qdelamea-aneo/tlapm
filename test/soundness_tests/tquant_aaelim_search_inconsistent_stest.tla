---- MODULE tquant_aaelim_search_inconsistent_stest ----
(* Each conjunct of the goal is an instance of the corresponding conjunct
   of the body, but for different variables: the first for b1, b2 <- v, w,
   the second for b1, b2 <- v, v.
   The theorem is false: the assumption is true for every behavior, and
   ENABLED (v' # v') is false. *)
EXTENDS TLAPS
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM ASSUME NEW VARIABLE v, NEW VARIABLE w, NEW VARIABLE u,
               \AA b1, b2 : ENABLED (b1' # b2') /\ ENABLED (b2' # b1')
        PROVE  ENABLED (v' # w') /\ ENABLED (v' # v')
BY AAElim
====
