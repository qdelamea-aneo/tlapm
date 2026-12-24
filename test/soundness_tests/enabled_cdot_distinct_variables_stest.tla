------------- MODULE enabled_cdot_distinct_variables_stest --------------

\* The same as enabled_distinct_variables_stest, for the operator \cdot.
\* In F(x), the x bound by the \EE and the declared x are two variables,
\* so the first formula is true for an intermediate state where they differ.
\* The second formula is false.

EXTENDS TLAPS

F(a) == \EE x : []<><<(x' # a') \cdot TRUE>>_x
G == \EE x : []<><<(x' # x') \cdot TRUE>>_x

VARIABLE x

THEOREM F(x) => G
BY ExpandCdot, PTL DEF F, G

============================================================
