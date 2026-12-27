---- MODULE names_first_meaning_test ----
(* A name that several modules define keeps the first meaning.  Definitions
   that use another meaning are not changed; as this meaning has no name, it is
   always expanded. *)
EXTENDS NamesTwo, NamesOne, TLAPS
THEOREM D = 2 /\ E = <<2>>
  BY DEF D, E
---- MODULE U ----
EXTENDS NamesOne, NamesTwo
THEOREM D = 1
  BY DEF D
====
---- MODULE V ----
EXTENDS NamesOne
INSTANCE NamesThree
THEOREM D = 1 /\ G = <<3>>
  BY DEF D, G
====
J == INSTANCE U
K == INSTANCE V
THEOREM J!D = 1 /\ J!E = <<2>> /\ K!D = 1 /\ K!G = <<3>>
  BY DEF J!D, J!E, K!D, K!G
====
nostderr: status:failed
