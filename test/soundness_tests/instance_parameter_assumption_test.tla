------- MODULE instance_parameter_assumption_test --------

\* The theorems of an instance with parameters, in formulas: I(x)!T is the
\* statement of T, without the assumptions of the instantiated modules.  So it
\* can be false, and it is not known.  Also through an instance of an instance.

---- MODULE M ----
CONSTANT c
ASSUME A == c = 1
ASSUME c # 5
THEOREM T == c = 1
BY A
THEOREM U == ASSUME NEW y, y = c PROVE y = 1
BY A
====

---- MODULE N ----
CONSTANT d
ASSUME B == d = 3
I(a) == INSTANCE M WITH c <- a
J(a, b) == INSTANCE M WITH c <- <<a, b>>
K == INSTANCE M WITH c <- d
====

VARIABLE x

I(a) == INSTANCE M WITH c <- a
P == INSTANCE N WITH d <- 8
Q(b) == INSTANCE N WITH d <- b

THEOREM I(x)!T <=> x = 1
BY DEF I!T

THEOREM I(x)!A <=> x = 1
BY DEF I!A

THEOREM P!I(x)!T <=> x = 1
BY DEF P!I!T

THEOREM Q(x)!J(6, 7)!T <=> <<6, 7>> = 1
BY DEF Q!J!T

THEOREM Q(x)!K!T <=> x = 1
BY DEF Q!K!T

==========================================================
