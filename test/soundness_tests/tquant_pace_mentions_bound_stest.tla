---- MODULE tquant_pace_mentions_bound_stest ----
(* The state function of the subscript, <<x, t>>, mentions the bound
   variable: from t = FALSE a step would have to change t and to leave
   <<x, t>> unchanged.
   The theorem is false of every behavior: t and x can never change, so
   that []<><<t' = ~t>>_t is false.  Counter-model: x = 0 forever. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ <<x, t>>' = <<x, t>>)]_<<t, <<x, t>>>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
