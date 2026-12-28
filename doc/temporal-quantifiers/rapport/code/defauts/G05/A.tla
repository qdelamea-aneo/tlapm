---- MODULE A ----
VARIABLE v
En(x) == ENABLED (v' # x')
D == <<En(v), 2>>
====
