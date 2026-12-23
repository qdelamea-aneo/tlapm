---- MODULE new_variable_test ----

\* NEW VARIABLE declares a variable, with both parsers: ENABLED quantifies
\* over its next value, which NEW STATE does not allow.

EXTENDS TLAPS, Integers

THEOREM ASSUME NEW VARIABLE x PROVE ENABLED (x' = 1)
BY ExpandENABLED

THEOREM ASSUME NEW VARIABLE x, x = 0, x' = x + 1 PROVE x' = 1
OBVIOUS

THEOREM ASSUME NEW VARIABLE x, [](x = 1) PROVE (x = 1)'
BY PTL

LEMMA L == ASSUME NEW VARIABLE x PROVE x' = 1 => ENABLED (x' = 1)
BY ExpandENABLED

THEOREM ASSUME NEW VARIABLE z PROVE z' = 1 => ENABLED (z' = 1)
BY ExpandENABLED

====
