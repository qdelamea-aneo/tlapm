------------- MODULE issue309_instantiate_test --------------

VARIABLE x

THEOREM ASSUME NEW c, \A t : <>(x = t) PROVE <>(x = c)
OBVIOUS

=============================================================
\* The two instances of <>(x = _) are the same symbol, applied to the
\* constant.  https://github.com/tlaplus/tlapm/issues/309
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
