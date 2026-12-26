---- MODULE instance_time_nested_hyp_clock_stest ----
(* The theorem is false: the behavior with h = FALSE, TRUE, FALSE, ...
   satisfies the three conjuncts.  (The theorem ClockExists of AuxClock is
   \EE h of the same formula.)

   Step <1>1 is false; it was proved from the instance of InstTimeB!L,
   read as ([](h = TRUE) => FALSE) => ~(h = TRUE). *)
EXTENDS TLAPS, Integers
VARIABLE h
Q == INSTANCE InstTimeB WITH c <- h
THEOREM NoClock == ~((h = FALSE) /\ [][h' = ~h]_h /\ []<><<h' = ~h>>_h)
  <1>1. [](h = TRUE => <>[](h = TRUE))  BY Q!L, PTL
  <1>2. <<h' = ~h>>_h /\ h = TRUE => ~((h = TRUE)') OBVIOUS
  <1>3. <<h' = ~h>>_h /\ h = FALSE => (h = TRUE)' OBVIOUS
  <1>4. (h = FALSE) /\ [h' = ~h]_h => (h = FALSE)' \/ (h = TRUE)' OBVIOUS
  <1>5. (h = TRUE) /\ [h' = ~h]_h => (h = FALSE)' \/ (h = TRUE)' OBVIOUS
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL
====
