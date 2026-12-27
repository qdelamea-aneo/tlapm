---- MODULE subexpression_instance_assumption_stest ----
(* The first part of I!A is the assumption H of Inner, that is TRUE, and not
   the definition H of this module. *)
EXTENDS TLAPS
---- MODULE Inner ----
ASSUME H == TRUE
A == H /\ TRUE
====
H == FALSE
I == INSTANCE Inner
THEOREM ~ I!A!1
  BY DEF H
====
sany-rejects: The theorem or assumption H cannot be named here
