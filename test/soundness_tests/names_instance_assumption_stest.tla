---- MODULE names_instance_assumption_stest ----
(* T has been proved from the assumption H.  U gets H after T. *)
EXTENDS NamesAssumeOne, TLAPS
---- MODULE U ----
EXTENDS K, NamesAssumeOne
====
I == INSTANCE U WITH c <- 5
THEOREM 5 = 1
  BY I!T
====
