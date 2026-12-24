---- MODULE nested_sequent_instance_state_ptl_stest ----

\* The theorem is false when P is the variable x of the module: its
\* assumption holds, because the variable x that the assumption declares
\* and the variable x of the module can take different values in the
\* next state, and its goal is ENABLED (x' # x').
\*
\* PTL identified the variable x declared by the assumption with the
\* variable x of the module, because they have the same name.  A state
\* operator P that is declared after a variable may depend on it, as a
\* definition made after the variable may: the renaming is then not an
\* instance of the assumption.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW STATE P,
               ASSUME NEW VARIABLE x PROVE ENABLED (x' # P')
        PROVE  ENABLED (x' # P')
BY PTL

====
sany-rejects: Multiply-defined symbol 'x'
