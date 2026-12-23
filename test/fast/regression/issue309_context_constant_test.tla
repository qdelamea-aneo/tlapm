------------- MODULE issue309_context_constant_test --------------

VARIABLE x

THEOREM ASSUME NEW a, NEW b, a = b PROVE <>(x = a) => <>(x = b)
OBVIOUS

==================================================================
\* The two instances of <>(x = _) are the same symbol, applied to the
\* constant.  https://github.com/tlaplus/tlapm/issues/309
stderr: status:proved
nostderr: status:failed
nostderr: ending abnormally
