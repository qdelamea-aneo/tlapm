------------- MODULE new_state_enabled_stest --------------

\* A declared state function is not a variable: s may be the constant 0,
\* and then ENABLED (s' = 1) is false.

EXTENDS TLAPS

THEOREM ASSUME NEW STATE s PROVE ENABLED (s' = 1)
BY ExpandENABLED

============================================================
