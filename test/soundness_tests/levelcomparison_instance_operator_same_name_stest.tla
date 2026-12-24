------------- MODULE levelcomparison_instance_operator_same_name_stest --------------

\* The conclusion of I!T is about the operator G of this module, not about the
\* one declared in the lemma T.  The lemma Bad is false.

EXTENDS TLAPS

---- MODULE M ----
CONSTANT F(_)
D(a) == F(a)
LEMMA T == ASSUME NEW CONSTANT G(_), NEW CONSTANT a PROVE F(a) = D(a)
BY DEF D
==================

CONSTANT G(_)
I == INSTANCE M WITH F <- G

LEMMA Bad == ASSUME NEW CONSTANT H(_), NEW CONSTANT a PROVE H(a) = I!D(a)
BY I!T, LevelComparison

============================================================
