---- MODULE nested_sequent_instance_action_ptl_stest ----

\* The theorem is false when A is the action x' = 0 about the variable x
\* of the module: A is enabled; the last assumption holds, because the
\* variable x that it declares is not the one of A; the goal is
\* ENABLED (x' = 1 /\ x' = 0).
\*
\* PTL identified the variable x declared by the assumption with the
\* variable x of the module, because they have the same name.  An
\* action operator A that is declared after a variable may depend on
\* it: the renaming is then not an instance of the assumption.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW ACTION A, ENABLED A,
               ASSUME NEW VARIABLE x PROVE ENABLED (x' = 1 /\ A)
        PROVE  ENABLED (x' = 1 /\ A)
BY PTL

====
sany-rejects: Multiply-defined symbol 'x'
