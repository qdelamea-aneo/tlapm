---- MODULE EEElim_message_test ----
(* The refusal names the assumption that is not invariant under
   stuttering. *)
EXTENDS TLAPS
VARIABLES x, y

H(h) == [](h = x) /\ [](h = 0)
G == [](x = 0)
LEMMA L == ASSUME NEW VARIABLE h PROVE H(h) => G
  OMITTED

THEOREM ASSUME y' = y, \EE h : H(h) PROVE G
BY L, EEElim
====
stderr: The rule EEElim does not apply
stderr: the context contains the usable assumption
stderr: which is not invariant under stuttering: it is an action-level formula
stderr: 1/[0-9]+ obligations failed
