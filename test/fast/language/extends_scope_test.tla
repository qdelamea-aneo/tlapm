---- MODULE extends_scope_test ----
(* The names of a module that extends two modules.  Both declare c and x: the
   names stand for the declarations of the first module.  Both contain LOCAL
   definitions of a name that is used here for a theorem. *)
EXTENDS ExtendsScopeA, ExtendsScopeB, TLAPS

P == TRUE
THEOREM T == P
BY DEF P
THEOREM P
BY T

THEOREM A = x
BY DEF A

THEOREM ASSUME x = 1 PROVE Same = 2
BY DEF Same

(* a submodule of an extended module *)
I == INSTANCE ExtendsScopeInner WITH d <- 3
THEOREM 3 > 0
BY I!Positive

(* submodules that extend modules that this module extends too, and each
   other *)
---- MODULE Inner1 ----
EXTENDS ExtendsScopeA, TLAPS
CONSTANT f
Q(u) == u = x /\ u = f
THEOREM A = x
BY DEF A
THEOREM P
BY T
====
---- MODULE Inner2 ----
EXTENDS Inner1
THEOREM ASSUME Q(0) PROVE x = 0 /\ f = 0
BY DEF Q
====
J == INSTANCE Inner1 WITH f <- c
THEOREM ASSUME J!Q(0) PROVE A = 0 /\ c = 0
BY DEF J!Q, A

====
