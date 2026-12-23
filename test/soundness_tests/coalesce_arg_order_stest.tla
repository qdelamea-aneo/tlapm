---- MODULE coalesce_arg_order_stest ----

\* Adapted from the test of https://github.com/tlaplus/tlapm/issues/376
\* in pull request 354.
\*
\* L says that v is eventually <<1, 2>>, and Bad says that v is
\* eventually <<2, 1>>.  A behavior with v = <<1, 2>> forever satisfies
\* L and refutes Bad.
\*
\* The arguments of the symbol that replaces <>(v = <<a, b>>) were
\* ordered by the positions of the declarations of a and b, which are
\* exchanged between L and Bad.

EXTENDS TLAPS

VARIABLE v

LEMMA L == ASSUME NEW a, NEW b, a = 1, b = 2
           PROVE  <>(v = <<a, b>>)
OMITTED

LEMMA Bad == ASSUME NEW b, NEW a, b = 1, a = 2
             PROVE  <>(v = <<a, b>>)
BY L

====
