---- MODULE coalesce_capture_tquant_ptl_stest ----

\* The theorem is false for every d.  R holds (take any x; d = d for
\* every d), while D(d) requires every value to be equal to d.
\*
\* PTL abstracts each \EE formula as one atom.  The atoms were named by
\* their printed text, where the constant d of the context and the
\* bound variable d of R are both printed "d".

EXTENDS TLAPS

D(a) == \EE x : \A d : [](x = x /\ d = a)
R    == \EE x : \A d : [](x = x /\ d = d)

THEOREM ASSUME NEW d PROVE R => D(d)
BY PTL DEF D, R

====
