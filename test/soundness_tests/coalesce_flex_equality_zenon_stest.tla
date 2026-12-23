---- MODULE coalesce_flex_equality_zenon_stest ----

\* Let x and y start at 1, let x stay 1, and let y become 0.  The
\* assumptions hold and the conclusion fails.
\*
\* A flexible variable must be part of the identity of the symbol that
\* replaces a []-formula.  If it were an argument of that symbol, the
\* equality x = y of the current values would allow replacing x by y.

EXTENDS TLAPS

VARIABLES x, y

THEOREM ASSUME x = y, [](x = 1) PROVE [](y = 1)
BY Zenon

====
