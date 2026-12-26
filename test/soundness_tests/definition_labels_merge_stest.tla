---- MODULE definition_labels_merge_stest ----
(* The two definitions named D differ only in the place of the label.  They
   were merged, so that T was about the first one. *)
EXTENDS TLAPS
---- MODULE M1 ----
LOCAL D == /\ lab :: 1 = 2
           /\ 1 = 1
====
---- MODULE M2 ----
LOCAL D == /\ 1 = 2
           /\ lab :: 1 = 1
THEOREM T == D!lab
  OBVIOUS
====
---- MODULE Both ----
EXTENDS M1, M2, TLAPS
THEOREM FALSE
  BY T
====
====
