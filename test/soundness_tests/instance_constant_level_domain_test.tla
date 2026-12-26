------- MODULE instance_constant_level_domain_test --------

\* M!T holds because c is a constant.  The prime is in the domain of a
\* declaration only.  It makes M a nonconstant module too, so c must be
\* replaced by a constant expression.  Otherwise c <- x proves x' = x from I!T,
\* which is false for a step that changes x.  SANY rejects the INSTANCE.

---- MODULE M ----
CONSTANT c
THEOREM T == ASSUME NEW y \in {c'} PROVE y = c
OBVIOUS
====

VARIABLE x

I == INSTANCE M WITH c <- x

THEOREM x' = x
<1>1. x' \in {x'} OBVIOUS
<1> QED BY <1>1, I!T

===========================================================
result: 3
stderr: Level error in instantiating module 'M': .* substituted for 'c' is 1
sany-rejects: Level error in instantiating module 'M':
