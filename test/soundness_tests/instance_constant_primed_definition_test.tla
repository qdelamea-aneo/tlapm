---- MODULE instance_constant_primed_definition_test ----

\* A primed definition also makes the instancee nonconstant, even when
\* the constant parameter itself is used unprimed in Id.
---- MODULE M ----
CONSTANT c
Id == c
Primed == c'
====

VARIABLE x

I == INSTANCE M WITH c <- x

====
\* https://github.com/tlaplus/tlapm/issues/213
result: 3
stderr: Level error in instantiating module 'M': .* substituted for 'c' is 1
sany-rejects: Level error in instantiating module 'M':
