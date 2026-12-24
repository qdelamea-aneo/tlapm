---- MODULE tquant_eeintro_search_budget_stest ----
(* A search for witnesses that cannot succeed and has very many
   candidates: every conjunct but the last one is a usable fact for any
   two of the eight variables.  The search is given up; this must be a
   refusal.
   The theorem is false: all variables always 7.  The assumptions hold,
   and no h6 satisfies [](h6 # h6). *)
EXTENDS TLAPS
VARIABLES v1, v2, v3, v4, v5, v6, v7, v8

THEOREM ASSUME [](v1 = v2), [](v1 = v3), [](v1 = v4), [](v1 = v5),
               [](v1 = v6), [](v1 = v7), [](v1 = v8), [](v2 = v3),
               [](v2 = v4), [](v2 = v5), [](v2 = v6), [](v2 = v7),
               [](v2 = v8), [](v3 = v4), [](v3 = v5), [](v3 = v6),
               [](v3 = v7), [](v3 = v8), [](v4 = v5), [](v4 = v6),
               [](v4 = v7), [](v4 = v8), [](v5 = v6), [](v5 = v7),
               [](v5 = v8), [](v6 = v7), [](v6 = v8), [](v7 = v8)
        PROVE  \EE h1, h2, h3, h4, h5, h6 :
                  /\ [](h1 = h2) /\ [](h2 = h3) /\ [](h3 = h4)
                  /\ [](h4 = h5) /\ [](h5 = h6) /\ [](h6 # h6)
BY EEIntro
====
