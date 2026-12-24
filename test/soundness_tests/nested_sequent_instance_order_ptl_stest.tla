---- MODULE nested_sequent_instance_order_ptl_stest ----

\* The lemma is valid: its state operator P is declared before its
\* variable y, hence P does not depend on y, and y' can differ from P'.
\* The theorem is false: its state operator P is declared after its
\* variable y and can be y, which gives ENABLED (y' # y').
\*
\* PTL identified the declarations of the lemma with the declarations
\* of the same names of the theorem.  This is not an instance of the
\* lemma: the operator that is put for P depends on the variable that
\* is put for y.

EXTENDS TLAPS

LEMMA L == ASSUME NEW STATE P, NEW VARIABLE y PROVE ENABLED (y' # P')
OMITTED

THEOREM ASSUME NEW VARIABLE y, NEW STATE P PROVE ENABLED (y' # P')
BY L, PTL

====
