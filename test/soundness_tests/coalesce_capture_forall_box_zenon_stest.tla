---- MODULE coalesce_capture_forall_box_zenon_stest ----

\* The theorem is false for x = {}.  F({}) holds since nothing is an
\* element of {}, while G({}) requires {} \notin y for every y and fails
\* for y = {{}}.
\*
\* Both []-formulas were named by the same printed text, with the same
\* argument list, although the constant x of the context and the bound
\* variable x occur in exchanged positions.

EXTENDS TLAPS

VARIABLE v

F(a) == \A x : [](v = v => x \notin a)
G(a) == \A x : [](v = v => a \notin x)

THEOREM ASSUME NEW x PROVE F(x) => G(x)
BY Zenon DEF F, G

====
