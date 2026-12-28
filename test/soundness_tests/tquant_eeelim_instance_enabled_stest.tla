---- MODULE tquant_eeelim_instance_enabled_stest ----
(* The message shows the ENABLED of an instance as \E v_1 : ENABLED ... *)
EXTENDS TLAPS
---- MODULE M ----
VARIABLE v
E == ENABLED (v' = v /\ v = 1)
====
VARIABLE y
I == INSTANCE M WITH v <- y
THEOREM (\EE x : x = y) => FALSE
<1>1. ASSUME NEW VARIABLE x, x = y PROVE I!E \/ TRUE
  OBVIOUS
<1> QED BY <1>1, EEElim DEF I!E
====
