---- MODULE definition_let_names_merge_stest ----
(* As definition_labels_merge_stest, with the names of LET definitions. *)
EXTENDS TLAPS
---- MODULE M1 ----
LOCAL D == LET F == 1  G == 2 IN <<F, G>>
====
---- MODULE M2 ----
LOCAL D == LET G == 1  F == 2 IN <<G, F>>
THEOREM T == D!:!F = 2
  OBVIOUS
====
---- MODULE Both ----
EXTENDS M1, M2, TLAPS
THEOREM FALSE
  BY T
====
====
