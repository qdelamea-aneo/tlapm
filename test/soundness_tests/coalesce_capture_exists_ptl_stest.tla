---- MODULE coalesce_capture_exists_ptl_stest ----

\* The theorem is false for c = {}.  G(c) holds for every c (take a
\* set different from c as witness), while H is false.
\*
\* The atoms that PTL makes of G(c) and H were named by their printed
\* text, where the constant c of the context and the bound variable c
\* of H are both printed "c".

EXTENDS TLAPS

G(z) == \E c : c # z
H    == \E c : c # c

THEOREM ASSUME NEW c PROVE G(c) => H
BY PTL DEF G, H

====
