---- MODULE names_instance_shared_assumption_test ----
(* The assumption of NamesAssume is an assumption of this module too, so the
   theorems of the instances need not assume it. *)
EXTENDS NamesAssume, TLAPS
---- MODULE Inner ----
EXTENDS NamesAssume
CONSTANT q, f(_)
THEOREM U == f(q) = q
  OMITTED
====
CONSTANT d, g(_)
I == INSTANCE Inner WITH q <- d, f <- g
J == INSTANCE NamesAssumeInner WITH q <- d, f <- g
THEOREM I!U /\ J!U
  BY I!U, J!U
(* With another c, it is assumed. *)
K == INSTANCE NamesAssumeInner WITH c <- d, q <- d, f <- g
THEOREM ASSUME d > 0 PROVE K!U
  BY K!U
====
nostderr: status:failed
