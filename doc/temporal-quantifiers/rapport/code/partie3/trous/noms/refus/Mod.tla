---- MODULE Mod ----
VARIABLE v
Peut(e) == ENABLED (v' # e')
Couple == <<Peut(v), 1>>
====
