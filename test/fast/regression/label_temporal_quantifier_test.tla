---- MODULE label_temporal_quantifier_test ----

\* References to labels in the scope of \EE and \AA.

EXTENDS TLAPS

VARIABLE y

P(a) == \EE x : lab(x) :: [](x = a)

THEOREM ASSUME [](y = y) PROVE P(y)!lab(y)
BY PTL

\* The arguments of a label may be in another order than the binders.
Q(a) == \EE x, z : \A c : lab(c, z, x) :: [](x = a /\ z # c)

THEOREM ASSUME NEW CONSTANT k, NEW VARIABLE w, [](y = y /\ w # k)
        PROVE  Q(y)!lab(k, w, y)
BY PTL

R(a) == \AA x : LET b == a IN lab(x) :: <>(x = b)

THEOREM ASSUME NEW VARIABLE w, <>(w = y) PROVE R(y)!lab(w)
BY PTL

====
\* PTL does not see through the labels that the SANY backend keeps.
parser: tlapm
command: ${TLAPM} --toolbox 0 0 ${FILE}
stderr: obligations proved
nostderr: obligations failed
nostderr: ending abnormally
