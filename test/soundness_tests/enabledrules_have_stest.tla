---- MODULE enabledrules_have_stest ----
(* HAVE and CASE introduce assumptions about the current step, also when
   they are hidden where the rule is used. *)
EXTENDS TLAPS
VARIABLE x

LEMMA x' = 1 => (ENABLED (x' = 0) => ENABLED FALSE)
<1> HAVE x' = 1
<1>1. (x' = 0) => FALSE
  OBVIOUS
<1> USE ONLY TRUE
<1> QED BY <1>1, ENABLEDrules
====
