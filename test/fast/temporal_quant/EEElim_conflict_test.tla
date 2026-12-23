---- MODULE EEElim_conflict_test ----
(* A rule pragma cannot be combined with a backend prover: the message
   says so. *)
EXTENDS TLAPS
VARIABLES x, y

H(h) == [](h = x) /\ [](h = 0)
G == [](x = 0)
LEMMA L == ASSUME NEW VARIABLE h PROVE H(h) => G
  OMITTED

THEOREM (\EE h : H(h)) => G
BY L, EEElim, PTL
====
stderr: cannot be combined with other proof methods
stderr: 1/[0-9]+ obligations failed
