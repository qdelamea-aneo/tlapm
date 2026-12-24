------------- MODULE instance_named_theorem_hidden_variable_stest --------------

\* Inner(q)!Spec is [](q = y), so Spec holds for every behavior, by taking
\* q equal to y.  The conclusion of the theorem requires that y is always
\* TRUE.  The theorem is false for a behavior where y is always FALSE.  In
\* the instance, q must not refer to the theorem Named instead of the
\* parameter of Inner (https://github.com/tlaplus/tlapm/issues/385).

EXTENDS TLAPS

---- MODULE InnerModule ----
VARIABLES q, y

THEOREM Named == TRUE
OBVIOUS

Spec == [](q = y)
============================

VARIABLE y

Inner(q) == INSTANCE InnerModule

Spec == \EE q : Inner(q)!Spec

THEOREM Spec => \EE q : Inner(TRUE)!Spec
BY PTL DEF Spec, Inner!Spec

============================================================
