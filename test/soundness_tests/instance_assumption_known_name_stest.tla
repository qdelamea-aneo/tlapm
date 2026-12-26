---- MODULE instance_assumption_known_name_stest ----
(* The assumption A of ScopeAssume was dropped, because the module ScopeLocal
   defines a LOCAL A.  Then the theorem did not depend on it. *)
EXTENDS Integers
I == INSTANCE ScopeAssumeLocal WITH c <- 5
THEOREM FALSE
BY I!Negative
====
