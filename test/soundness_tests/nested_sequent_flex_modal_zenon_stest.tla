---- MODULE nested_sequent_flex_modal_zenon_stest ----

\* Bad is false in a behavior where x = 1 forever.  The lemma is valid:
\* if x always equals 1, it equals 1 in the next state.
\*
\* The lemma was given to the first-order provers as
\*   \A x, x' : h(x) => x' = 1
\* where h(x) stands for [](x = 1).  This makes the truth of [](x = 1)
\* depend only on the current value of x, and x' independent of it, so
\* that h is false of every value.

EXTENDS TLAPS

LEMMA Lem == ASSUME NEW VARIABLE x, [](x = 1) PROVE x' = 1
OMITTED

THEOREM Bad == ASSUME NEW VARIABLE x PROVE ~[](x = 1)
BY ONLY Lem, Zenon

====
