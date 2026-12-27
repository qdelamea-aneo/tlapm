---- MODULE subexpression_hidden_variable_stest ----
(* P!1 is about the first h. *)
EXTENDS TLAPS
VARIABLE h
THEOREM TRUE
<1> DEFINE P == h = 0 /\ TRUE
<1>1. ASSUME NEW VARIABLE h, h = 0
      PROVE  P!1
  BY <1>1
<1> QED
  OBVIOUS
====
sany-rejects: Multiply-defined symbol
