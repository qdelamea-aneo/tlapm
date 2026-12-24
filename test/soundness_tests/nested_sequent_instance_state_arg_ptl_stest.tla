---- MODULE nested_sequent_instance_state_arg_ptl_stest ----

\* The theorem is false when P(a) is the variable x of the module, for
\* every a: its assumption holds, because the variable x that the
\* assumption declares and the variable x of the module can take
\* different values in the next state, and its goal is
\* ENABLED (x' # x').
\*
\* PTL identified the variable x declared by the assumption with the
\* variable x of the module, on which the state operator P, declared
\* after it, may depend.

EXTENDS TLAPS

VARIABLE x

THEOREM ASSUME NEW STATE P(_),
               ASSUME NEW VARIABLE x PROVE ENABLED (x' # P(1)')
        PROVE  ENABLED (x' # P(1)')
BY PTL

====
sany-rejects: Multiply-defined symbol 'x'
