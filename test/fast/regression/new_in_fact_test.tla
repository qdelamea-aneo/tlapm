---- MODULE new_in_fact_test ----
(* The expansion of ENABLED reads the facts of the obligation again.  A fact can
   declare a name that is declared before it, for example in a hidden theorem of
   an instance: this is not a NEW in the scope of the same name. *)
EXTENDS Naturals, TLAPS
VARIABLE x
G == INSTANCE new_in_fact_module
THEOREM (ENABLED (x' = x + 1)) = TRUE
  BY ExpandENABLED
THEOREM ((x' = 1) \cdot (x' = 2)) => TRUE
  BY ExpandCdot
THEOREM (ENABLED (x' = 1)) => TRUE
  BY Lambdify
LEMMA L == ASSUME NEW VARIABLE g PROVE g = g
  OBVIOUS
THEOREM ASSUME NEW VARIABLE g PROVE (ENABLED (g' = g + 1)) = TRUE
  BY L, ExpandENABLED
THEOREM ASSUME NEW VARIABLE g, NEW d PROVE (ENABLED (g' = d)) = TRUE
<1>1. ASSUME NEW c PROVE c = c
  OBVIOUS
<1>2. ASSUME NEW c PROVE (ENABLED (g' = c)) = TRUE
  BY <1>1, ExpandENABLED
<1> QED
  BY <1>2
====
nostderr: status:failed
