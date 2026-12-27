---- MODULE subexpression_instance_theorem_stest ----
(* The first part of I!A is the theorem T of Inner, that is y = 0, and not the
   theorem T of this module. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
CONSTANT q
THEOREM T == q = 0
  OMITTED
A == T /\ q = q
====
CONSTANT y
THEOREM T == y = y
  OBVIOUS
I == INSTANCE Inner WITH q <- y
THEOREM I!A!1
  BY T
====
sany-rejects: The theorem or assumption T cannot be named here
