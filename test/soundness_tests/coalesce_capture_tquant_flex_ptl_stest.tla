---- MODULE coalesce_capture_tquant_flex_ptl_stest ----

\* The theorem is false in every behavior.  G(v) holds: choose the
\* hidden variable different from v in every state.  H is false: no
\* variable is different from itself.
\*
\* The free variable v of the context was printed "VARIABLE_v_" in the
\* name of the atom, which is also the name of the variable bound by
\* \EE in H.

EXTENDS TLAPS

G(z) == \EE VARIABLE_v_ : [](VARIABLE_v_ # z)
H    == \EE VARIABLE_v_ : [](VARIABLE_v_ # VARIABLE_v_)

THEOREM ASSUME NEW VARIABLE v PROVE G(v) => H
BY PTL DEF G, H

====
