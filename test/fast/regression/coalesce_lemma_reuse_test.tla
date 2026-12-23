---- MODULE coalesce_lemma_reuse_test ----

\* Adapted from the tests of https://github.com/tlaplus/tlapm/issues/376
\* in pull request 354.
\*
\* The symbol that replaces a temporal formula, and the order of its
\* arguments, do not depend on the names of the constants of the
\* context, nor on the order of their declarations.

EXTENDS TLAPS

VARIABLE v

LEMMA L == ASSUME NEW a, NEW b PROVE <>(v = <<a, b>>) => <>(v = <<a, b>>)
OBVIOUS

LEMMA L2 == ASSUME NEW a, NEW b, a = 1, b = 2 PROVE <>(v = <<a, b>>)
OMITTED

THEOREM ASSUME NEW b, NEW a, a = 1, b = 2 PROVE <>(v = <<a, b>>)
BY L2

THEOREM ASSUME NEW d, NEW e, NEW f, e = 1, f = 2 PROVE <>(v = <<e, f>>)
BY L2

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
