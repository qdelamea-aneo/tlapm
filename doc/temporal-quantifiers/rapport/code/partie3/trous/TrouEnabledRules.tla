--------------------------- MODULE TrouEnabledRules ---------------------------
(* The pragma ENABLEDrules, used under an assumption about the next state.    *)
EXTENDS TLAPS
VARIABLE x

LEMMA L == ASSUME NEW c \in {x'} PROVE ENABLED (x' # c) => ENABLED FALSE
<1>1. (x' # c) => FALSE  OBVIOUS              \* true: here c is x'
<1>. QED BY <1>1, ENABLEDrules                \* wrong: c is fixed, x' is not

LEMMA E == ASSUME NEW c PROVE ENABLED (x' # c) /\ ~ENABLED FALSE
<1>1. \E y : y # c
  <2>1. {c} # c \/ {} # c  OBVIOUS
  <2>. QED BY <2>1
<1>. QED BY <1>1, ExpandENABLED

THEOREM FALSE
<1>1. \A c \in {x'} : FALSE  BY L, E
<1>. QED BY <1>1
================================================================================
