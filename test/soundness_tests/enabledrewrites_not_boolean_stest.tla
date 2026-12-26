---- MODULE enabledrewrites_not_boolean_stest ----
(* The value of ENABLED c is Boolean, also if the value of c is not. *)
EXTENDS TLAPS

LEMMA A == ASSUME NEW c PROVE (ENABLED c) = c
  BY ENABLEDrewrites
LEMMA B == ASSUME NEW c PROVE (ENABLED c) \in BOOLEAN
  BY ExpandENABLED
LEMMA C == ASSUME NEW c PROVE c \in BOOLEAN
  BY A, B

THEOREM FALSE
<1>1. {} \in BOOLEAN /\ {{}} \in BOOLEAN /\ {{{}}} \in BOOLEAN
  BY C
<1>2. {} # {{}} /\ {{}} # {{{}}} /\ {} # {{{}}}
  OBVIOUS
<1> QED BY <1>1, <1>2
====
