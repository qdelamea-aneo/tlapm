---- MODULE nested_sequent_new_constant_ptl_stest ----

\* Bad is false whenever c = d.  The lemma is valid: its assumption says
\* that every value equals d, which is false (take {} and {{}}).
\*
\* PTL dropped the declaration NEW c of the assumption of the lemma and
\* read the lemma as (c = d) => FALSE, where c was identified by name
\* with the constant c of the theorem.

EXTENDS TLAPS

CONSTANT d

LEMMA NB == ASSUME ASSUME NEW c PROVE c = d PROVE FALSE
OMITTED

THEOREM Bad == ASSUME NEW c, c = d PROVE FALSE
BY NB, PTL

====
