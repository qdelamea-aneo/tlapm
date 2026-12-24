---- MODULE fingerprint_definition_order_test ----

\* The first theorem is valid: Z is defined before the variable w is
\* declared, so that w' can differ from Z'.  The second theorem is
\* false.  In its proof, step <1>1 is valid for the variable w that it
\* declares, and PTL must not use it for the variable w of the theorem,
\* which is W.
\*
\* The obligations of the first theorem and of step <1>2 differ only by
\* the order of the declaration of w and of the definition of Z or W.
\* They had the same fingerprint, so that in the second run the result
\* stored for the first theorem was reused for step <1>2, and the
\* module was reported as proved.

EXTENDS TLAPS

VARIABLE u

Z == u

LEMMA L == ASSUME NEW VARIABLE w PROVE ENABLED (w' # Z')
OMITTED

THEOREM ASSUME NEW VARIABLE w PROVE ENABLED (w' # Z')
BY L, PTL

THEOREM ASSUME NEW VARIABLE w PROVE FALSE
<1> DEFINE W == w
<1> HIDE DEF W
<1>1. ASSUME NEW VARIABLE w PROVE ENABLED (w' # W')
  OMITTED
<1>2. ENABLED (w' # W')
  BY <1>1, PTL
<1>3. ~ ENABLED (w' # w')
  BY ExpandENABLED
<1> QED BY <1>2, <1>3 DEF W

====
command: rm -rf .tlacache/fingerprint_definition_order_test.tlaps
command: ${TLAPM} --toolbox 0 0 ${FILE}
command: ${TLAPM} --toolbox 0 0 ${FILE}
stderr: obligations failed
nostderr: obligations proved
nostderr: ending abnormally
sany-rejects: Multiply-defined symbol 'w'
