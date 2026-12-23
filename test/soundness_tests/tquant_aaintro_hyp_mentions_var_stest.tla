---- MODULE tquant_aaintro_hyp_mentions_var_stest ----
(* The fact given to AAIntro has a hypothesis about its variable.
   The fact <1>1 is trivially valid.
   The theorem \AA x : [](x = 0) is false for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \AA x : [](x = 0)
<1>1. ASSUME NEW VARIABLE x, [](x = 0) PROVE [](x = 0)
  BY <1>1
<1> QED BY <1>1, AAIntro
====
