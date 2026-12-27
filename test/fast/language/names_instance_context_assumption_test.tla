---- MODULE names_instance_context_assumption_test ----
(* T is proved from the assumptions of this module.  So the theorem of the
   instance assumes for the new constant what they say about c. *)
EXTENDS NamesConstant, TLAPS
CONSTANTS Small(_), Large(_)
Good(n) == Small(n)
ASSUME Bound == Good(c)
ASSUME All == \A n : Small(n) => Large(n)
---- MODULE U ----
EXTENDS NamesConstant
THEOREM T == Large(c)
  BY Bound, All DEF Good
====
CONSTANT d
I == INSTANCE U WITH c <- d
THEOREM ASSUME Small(d) PROVE Large(d)
  BY I!T DEF Good
====
nostderr: status:failed
