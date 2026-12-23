---- MODULE coalesce_capture_box_tquant_zenon_stest ----

\* The theorem is false in every behavior.  D(x) holds: choose the
\* hidden variable different from x in every state.  R(x) is false: no
\* variable is different from itself.
\*
\* The free variable x of the context was printed "VARIABLE_x_" in the
\* name of the []-formula, which is also the name of the variable bound
\* by \EE in R, and both formulas got the same argument list.

EXTENDS TLAPS

VARIABLE x

D(a) == [](\EE VARIABLE_x_ : [](VARIABLE_x_ # a /\ a = a))
R(a) == [](\EE VARIABLE_x_ : [](VARIABLE_x_ # VARIABLE_x_ /\ a = a))

THEOREM D(x) => R(x)
BY Zenon DEF D, R

====
