---- MODULE tquant_eeintro_search_inconsistent_stest ----
(* Each conjunct of the body is a usable fact for SOME variables, but not
   all of them for the same ones: [](h1 = 0) for v, [](h2 = 1) for w,
   [](h1 = h2) for p and q.
   The theorem is false: v always 0, w always 1, p and q always 5.  No
   h1, h2 are always 0, always 1 and always equal. *)
EXTENDS TLAPS, Naturals
VARIABLES a1, a2, a3, a4, a5, a6, a7, a8

THEOREM ASSUME NEW VARIABLE v, NEW VARIABLE w, NEW VARIABLE p, NEW VARIABLE q,
               [](v = 0), [](w = 1), [](p = q)
        PROVE  \EE h1, h2 : [](h1 = 0) /\ [](h2 = 1) /\ [](h1 = h2)
BY EEIntro
====
