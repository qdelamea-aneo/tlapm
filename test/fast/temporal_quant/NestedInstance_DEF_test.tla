---- MODULE NestedInstance_DEF_test ----
(* Earlier versions bound the ENABLED of a module instantiated through
   two levels of INSTANCE to a definition R!EnabledWrapper, a copy of a
   dummy definition of the module TLAPS.  There is no such definition any
   more, and the name cannot be cited: tlapm reports the DEF and ignores
   it (SANY rejects the module: the operator is unknown).
   The theorem is true and needs no definition. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE NestedMid
THEOREM R!I(v)!En => R!I(v)!En
BY DEF R!I!En, R!EnabledWrapper
====
stderr: R!EnabledWrapper. cannot be used in a DEF clause
stderr: All 1 obligation proved
sany-rejects: Unknown operator
