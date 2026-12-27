---- MODULE NamesAssumeInner ----
(* For names_instance_shared_assumption_test. *)
EXTENDS NamesAssume
CONSTANT q, f(_)
THEOREM U == f(q) = q
OMITTED
====
