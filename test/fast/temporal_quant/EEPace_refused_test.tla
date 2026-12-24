---- MODULE EEPace_refused_test ----
(* Uses of EEPace that are refused although the theorems are true: the
   rule accepts one shape.  Each theorem below has exactly one obligation,
   which must fail.

   Why they are true: for a behavior s0, s1, s2, ... take s0, s0, s1, s1,
   ... (R2 to R7) or s0, s1, s1, s2, s2, ... (R1), which differ from it by
   stuttering steps only, and let t change at every step. *)
EXTENDS TLAPS
VARIABLES x, y

(* the initial value TRUE: x changes in the steps from t = TRUE, the first
   step included *)
THEOREM R1 == \EE t : /\ t = TRUE
                      /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* the subscript t alone: a weaker formula *)
THEOREM R2 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ x' = x)]_t
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* UNCHANGED of a state function that is not the rest of the subscript *)
THEOREM R3 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ UNCHANGED y)]_<<t, x>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* the subscript has one more component than the tuple that stutters *)
THEOREM R4 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x, y>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* the implication instead of the disjunction *)
THEOREM R5 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (~t => x' = x)]_<<t, x>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* the primes are distributed over the tuple *)
THEOREM R6 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ <<x', y'>> = <<x, y>>)]_<<t, x, y>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* a fourth conjunct, even a valid one *)
THEOREM R7 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
                      /\ []<><<t' = ~t>>_t
                      /\ [](x = x)
BY EEPace
====
stderr: 7/[0-9]+ obligations failed
