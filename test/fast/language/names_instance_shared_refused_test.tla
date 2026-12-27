---- MODULE names_instance_shared_refused_test ----
(* U and this module extend NamesAssume, so its c is one constant, and U uses
   the assumption about it.  An instance that replaces c is not supported. *)
EXTENDS NamesAssume, TLAPS
---- MODULE U ----
EXTENDS NamesAssume
THEOREM T == c > 0
  BY Positive
====
I == INSTANCE U WITH c <- 0
THEOREM 0 > 0
  BY I!T
====
result: 3
stderr: in common with the module that contains it
nostderr: status:proved
