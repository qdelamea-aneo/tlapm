---- MODULE nested_sequent_new_variable_ptl_stest ----

\* Bad is false in a behavior where z = 0.  The lemma is valid: its
\* assumption says that every variable equals 0.
\*
\* PTL dropped the declaration NEW VARIABLE z of the assumption of the
\* lemma and read the lemma as (z = 0) => FALSE, where z was identified
\* by name with the variable z of the theorem.

EXTENDS TLAPS

LEMMA NB == ASSUME ASSUME NEW VARIABLE z PROVE z = 0 PROVE FALSE
OMITTED

THEOREM Bad == ASSUME NEW VARIABLE z, z = 0 PROVE FALSE
BY NB, PTL

====
