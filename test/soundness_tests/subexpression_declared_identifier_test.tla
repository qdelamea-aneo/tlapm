---- MODULE subexpression_declared_identifier_test ----
(* T!2 mentions the identifier c, which is declared in the ASSUME.  It was read
   as \A u : u = u, which made S a true statement. *)
EXTENDS TLAPS
THEOREM T == ASSUME NEW c PROVE \A u : u = c
OMITTED
THEOREM S == T!2
OBVIOUS
====
result: 3
stderr: subexpression of ASSUME/PROVE uses identifiers declared therein
nostderr: status:proved
sany-rejects: Error parsing module using SANY backend
