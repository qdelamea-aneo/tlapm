---- MODULE EEElim_leading_message_test ----
(* The message for a fact that declares a constant before its variable
   says how to restate it. *)
EXTENDS TLAPS, Naturals
VARIABLE x

H(h, n) == [](h = x) /\ [](h = n)
LEMMA L == ASSUME NEW n \in Nat, NEW VARIABLE h PROVE H(h, n) => [](x = n)
  OMITTED

THEOREM ASSUME NEW k \in Nat PROVE (\EE h : H(h, k)) => [](x = k)
BY L, EEElim
====
stderr: The rule EEElim does not apply
stderr: before the declaration of its variables
stderr: ASSUME NEW VARIABLE
stderr: 1/[0-9]+ obligations failed
