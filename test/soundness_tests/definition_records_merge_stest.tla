---- MODULE definition_records_merge_stest ----
(* As definition_labels_merge_stest, with the order of record components. *)
EXTENDS TLAPS
---- MODULE M1 ----
LOCAL D == [a |-> 1, b |-> 2]
====
---- MODULE M2 ----
LOCAL D == [b |-> 2, a |-> 1]
THEOREM T == D!1 = 2
  OBVIOUS
====
---- MODULE Both ----
EXTENDS M1, M2, TLAPS
THEOREM FALSE
  BY T
====
====
