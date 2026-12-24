---- MODULE nested_sequent_lemma_ptl_test ----

\* PTL uses a lemma ASSUME NEW ... PROVE ... for the declarations of the
\* same names and kinds in the context of the obligation.

EXTENDS TLAPS

VARIABLE x

P(c) == x = c
Q(c) == x # c

LEMMA Constant == ASSUME NEW c, [](P(c) => Q(c)') PROVE P(c) => [](P(c) => Q(c)')
OMITTED

THEOREM ASSUME NEW c, [](P(c) => Q(c)') PROVE P(c) => Q(c)'
BY Constant, PTL

LEMMA Bounded == ASSUME NEW S, NEW c \in S, [](P(c) => Q(c)') PROVE P(c) => [](P(c) => Q(c)')
OMITTED

THEOREM ASSUME NEW S, NEW c \in S, [](P(c) => Q(c)') PROVE P(c) => Q(c)'
BY Bounded, PTL

LEMMA Temporal == ASSUME NEW TEMPORAL F, NEW TEMPORAL G, [](F => G)
                  PROVE  []F => []G
OMITTED

THEOREM ASSUME NEW TEMPORAL F, NEW TEMPORAL G, [](F => G), []F
        PROVE  G
BY Temporal, PTL

LEMMA Variable == ASSUME NEW VARIABLE v, [](v = 0) PROVE [](v' = 0)
OMITTED

THEOREM ASSUME NEW VARIABLE v, [](v = 0) PROVE v' = 0
BY Variable, PTL

\* A lemma about a variable may use a definition that is constant.
K == 0

LEMMA Definition == ASSUME NEW VARIABLE v, [](v = K) PROVE [](v' = K)
OMITTED

THEOREM ASSUME NEW VARIABLE v, [](v = K) PROVE v' = K
BY Definition, PTL

\* A lemma about a variable may use a definition that is not constant, if
\* the definition is made before the declaration of the variable for which
\* the lemma is used: the definition cannot mention that variable.
Inv(h) == [](h = x)

LEMMA Earlier == ASSUME NEW VARIABLE h PROVE Inv(h) => <>(h = 1)
OMITTED

THEOREM ASSUME NEW VARIABLE h, Inv(h) PROVE <>(h = 1)
BY Earlier, PTL

\* The assumptions of a lemma that declare nothing are implications.
LEMMA Nested == ASSUME NEW c, ASSUME P(c) PROVE Q(c)' PROVE P(c) => Q(c)'
OMITTED

THEOREM ASSUME NEW c, P(c) => Q(c)' PROVE P(c) => Q(c)'
BY Nested, PTL

====
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
parser: tlapm
