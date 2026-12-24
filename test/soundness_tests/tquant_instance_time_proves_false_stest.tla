---- MODULE tquant_instance_time_proves_false_stest ----
(* THEOREM FALSE, with no OMITTED step and no axiom.  The steps <1>1
   (EEClock) and <1> QED (EEElim) are correct uses of the rules.  What
   must fail is <2>1, which is false for the clock h = FALSE, TRUE, ...:
   it was proved by PTL from the instance for h of InstTimeB!L, whose
   nested hypothesis c = TRUE kept the time "always" of the constant
   module. *)
EXTENDS TLAPS, Integers
Q(v) == INSTANCE InstTimeB WITH c <- v
THEOREM FALSE
<1>1. \EE h : (h = FALSE) /\ [][h' = ~h]_h /\ []<><<h' = ~h>>_h
  BY EEClock
<1>2. ASSUME NEW VARIABLE h
      PROVE (h = FALSE) /\ [][h' = ~h]_h /\ []<><<h' = ~h>>_h => FALSE
  <2>1. [](h = TRUE => <>[](h = TRUE))  BY Q(h)!L, PTL
  <2>2. <<h' = ~h>>_h /\ h = TRUE => ~((h = TRUE)') OBVIOUS
  <2>3. <<h' = ~h>>_h /\ h = FALSE => (h = TRUE)' OBVIOUS
  <2>4. (h = FALSE) /\ [h' = ~h]_h => (h = FALSE)' \/ (h = TRUE)' OBVIOUS
  <2>5. (h = TRUE) /\ [h' = ~h]_h => (h = FALSE)' \/ (h = TRUE)' OBVIOUS
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, PTL
<1> QED BY <1>1, <1>2, EEElim
====
