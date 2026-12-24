---- MODULE fingerprint_declaration_order_test ----

\* The first theorem is valid: its state operator P is declared before
\* its variable y, hence P does not depend on y.  The second theorem is
\* false: its state operator P is declared after its variable y and can
\* be y, which gives ENABLED (y' # y').  PTL uses the lemma for the
\* first theorem and not for the second one.
\*
\* The two obligations differ only by the order of the declarations of
\* y and P.  They had the same fingerprint, so that in the second run
\* the result stored for the first theorem was reused for the second
\* theorem, and the module was reported as proved.

EXTENDS TLAPS

LEMMA L == ASSUME NEW STATE P, NEW VARIABLE y PROVE ENABLED (y' # P')
OMITTED

THEOREM ASSUME NEW STATE P, NEW VARIABLE y PROVE ENABLED (y' # P')
BY L, PTL

THEOREM ASSUME NEW VARIABLE y, NEW STATE P PROVE ENABLED (y' # P')
BY L, PTL

====
command: rm -rf .tlacache/fingerprint_declaration_order_test.tlaps
command: ${TLAPM} --toolbox 0 0 ${FILE}
command: ${TLAPM} --toolbox 0 0 ${FILE}
stderr: obligations failed
nostderr: obligations proved
nostderr: ending abnormally
