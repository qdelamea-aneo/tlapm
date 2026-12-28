---- MODULE Main ----
\* Theoreme faux : R est la formule 1 = 2.
THEOREM T == ASSUME TRUE PROVE LET h == 1 IN (h = 2) \/ TRUE
h == 2
R == T!2!1!1
THEOREM R   BY DEF R, h
====
