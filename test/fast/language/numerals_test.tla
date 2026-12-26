---- MODULE numerals_test ----
(* Numerals in every notation, with leading zeros, up to 2^62 - 1. *)
EXTENDS TLAPS, Naturals
THEOREM \b101 = 5 /\ \o17 = 15 /\ \hfF = 255 /\ 007 = 7 /\ 00 = 0
BY SMT
THEOREM 007 = 7 /\ \h00a = 10
OBVIOUS
THEOREM \h3fffFFFFffffFFFF = 4611686018427387903
BY SMT
====
