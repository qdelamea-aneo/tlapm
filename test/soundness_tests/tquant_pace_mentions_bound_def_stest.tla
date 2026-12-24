---- MODULE tquant_pace_mentions_bound_def_stest ----
(* As tquant_pace_mentions_bound_stest, the bound variable being hidden
   in a definition: V(t) is <<x, t>>.
   The theorem is false of every behavior.  Counter-model: x = 0 forever. *)
EXTENDS TLAPS
VARIABLES x, y

V(s) == <<x, s>>
Tick(t) == t' = ~t /\ (t \/ UNCHANGED V(t))
THEOREM \EE t : /\ t = FALSE
              /\ [][Tick(t)]_<<t, V(t)>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
