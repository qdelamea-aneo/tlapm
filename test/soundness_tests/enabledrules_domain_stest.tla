---- MODULE enabledrules_domain_stest ----
(* The domain of NEW c \in {x'} is an assumption of level 2 that the check of
   ENABLEDrules does not see. *)
EXTENDS TLAPS
VARIABLE x

LEMMA L == ASSUME NEW c \in {x'} PROVE ENABLED (x' # c) => ENABLED FALSE
<1>1. (x' # c) => FALSE
  OBVIOUS
<1> QED BY <1>1, ENABLEDrules

LEMMA E == ASSUME NEW c PROVE ENABLED (x' # c) /\ ~ENABLED FALSE
<1>1. \E y : y # c
  <2>1. {c} # c \/ {} # c
    OBVIOUS
  <2> QED BY <2>1
<1> QED BY <1>1, ExpandENABLED

LEMMA N == ASSUME NEW c \in {x'} PROVE FALSE
  BY L, E

THEOREM Bad == FALSE
<1>1. x' \in {x'}
  OBVIOUS
<1>2. \A c \in {x'} : FALSE
  BY N
<1> QED BY <1>1, <1>2
====
