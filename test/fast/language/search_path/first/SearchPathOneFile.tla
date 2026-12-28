---- MODULE SearchPathOneFile ----
(* The order of EXTENDS in OneFile decides what OneFileName means. *)
EXTENDS OneFile
THEOREM OneFileName = "Z"
  BY DEF OneFileName
====
---- MODULE OneFileA ----
OneFileName == "A"
====
---- MODULE OneFileZ ----
OneFileName == "Z"
====

---- MODULE OneFile ----
EXTENDS OneFileZ, OneFileA
====
