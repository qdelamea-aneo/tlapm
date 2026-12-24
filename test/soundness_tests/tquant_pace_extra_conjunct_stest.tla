---- MODULE tquant_pace_extra_conjunct_stest ----
(* A fourth conjunct, which constrains x.
   The theorem is false: x = 1 forever. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
              /\ []<><<t' = ~t>>_t
              /\ [](x = 0)
BY EEPace
====
