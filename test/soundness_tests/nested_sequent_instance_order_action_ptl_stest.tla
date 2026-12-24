---- MODULE nested_sequent_instance_order_action_ptl_stest ----

\* The lemma is valid: its action operator A is declared before its
\* variable y, hence A does not depend on y, and a state that is
\* reached by a step of A can be changed to have y = 1.  The theorem is
\* false: its action operator A is declared after its variable y and
\* can be y' = 0, which gives ENABLED (y' = 1 /\ y' = 0).
\*
\* PTL identified the declarations of the lemma with the declarations
\* of the same names of the theorem.  This is not an instance of the
\* lemma: the operator that is put for A depends on the variable that
\* is put for y.

EXTENDS TLAPS

LEMMA L == ASSUME NEW ACTION A, NEW VARIABLE y, ENABLED A
           PROVE  ENABLED (y' = 1 /\ A)
OMITTED

THEOREM ASSUME NEW VARIABLE y, NEW ACTION A, ENABLED A
        PROVE  ENABLED (y' = 1 /\ A)
BY L, PTL

====
