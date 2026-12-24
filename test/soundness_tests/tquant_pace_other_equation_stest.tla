---- MODULE tquant_pace_other_equation_stest ----
(* x' = y instead of x' = x: t can leave FALSE only in a step that
   makes x equal to y.
   The theorem is false: x = 0 and y = 1 forever; t never changes. *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE t : /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ x' = y)]_<<t, x>>
              /\ []<><<t' = ~t>>_t
BY EEPace
====
