---- MODULE nested_sequent_instance_enabled_ptl_stest ----

\* The theorem is false: it says ENABLED (z' # z').  The lemma is valid:
\* its variable z and the variable z of the module, on which Z depends,
\* can take different values in the next state.
\*
\* PTL identified the variable z declared by the lemma with the variable
\* z of the module, because they have the same name.  Renaming a
\* variable into a variable that occurs in the formula is not a correct
\* instantiation in the scope of ENABLED.

EXTENDS TLAPS

VARIABLE z

Z == z

LEMMA L == ASSUME NEW VARIABLE z PROVE ENABLED (z' # Z')
OMITTED

THEOREM ENABLED (z' # Z')
<1> HIDE DEF Z
<1> QED BY L, PTL

====
sany-rejects: Multiply-defined symbol 'z'
