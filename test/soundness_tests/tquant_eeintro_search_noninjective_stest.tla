---- MODULE tquant_eeintro_search_noninjective_stest ----
(* Many declared variables and four bound variables.  The first conjunct
   of the body is a usable fact only if h1 and h2 are replaced by the SAME
   variable v, which is not allowed.
   The theorem is false: the assumptions hold when v is always 0 and w
   always 1 (v' # v' is never possible), and ENABLED (h1' # h2') is true
   for any two different variables, so the first conjunct fails for every
   choice of h1 and h2. *)
EXTENDS TLAPS
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM ASSUME NEW VARIABLE v, NEW VARIABLE w, NEW VARIABLE u,
               [](v = 0), [](w = 1), ~ENABLED (v' # v')
        PROVE  \EE h1, h2, h3, h4 :
                  ~ENABLED (h1' # h2') /\ [](h3 = 0) /\ [](h4 = 1)
BY EEIntro
====
