------------- MODULE enabled_distinct_variables_stest --------------

\* In F(x), the x bound by the \EE and the declared x are two variables, so
\* ENABLED (x' # a') is true.  ENABLED (x' # x') is false.  The expansion
\* of ENABLED must quantify over the next values of both variables.  The
\* theorem is false for every behavior.

EXTENDS TLAPS

F(a) == \EE x : [](ENABLED (x' # a'))
G == \EE x : [](ENABLED (x' # x'))

VARIABLE x

THEOREM F(x) => G
BY ExpandENABLED, PTL DEF F, G

============================================================
