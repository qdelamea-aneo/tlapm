---- MODULE nested_sequent_instance_later_definition_ptl_stest ----

\* The theorem is false. Step <1>1 is valid: its variable w and the variable
\* w of the theorem, on which Z depends, can take different values in the
\* next state. Step <1>2 says that the instance of <1>1 at the variable w
\* of the theorem is false.
\*
\* PTL may use <1>1 for the variable w of the theorem only if no definition
\* used in <1>1 can mention that variable. Z is defined after the
\* declaration of w, so it can.

EXTENDS TLAPS

THEOREM ASSUME NEW VARIABLE w PROVE FALSE
<1> DEFINE Z == w
<1> HIDE DEF Z
<1>1. ASSUME NEW VARIABLE w PROVE ENABLED (w' # Z')
  OMITTED
<1>2. ~ ENABLED (w' # w')
  BY ExpandENABLED
<1>3. ENABLED (w' # Z') => ENABLED (w' # w')
  OMITTED
<1> QED BY <1>1, <1>2, <1>3, PTL

====
sany-rejects: Expr.Anon: hidden identifier
